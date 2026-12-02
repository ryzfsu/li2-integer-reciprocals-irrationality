/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G030.Coordinates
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
def q11EdgeS003G030082F02U : Rat := ((1523028148814389981 : Rat) / 316118710728845000)
def q11EdgeS003G030082F02LogArgument : Rat := ((2337127503457944135305033057778180361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082F02AtanArgument : Rat := ((1523028148814389981 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082F02U_exact : q11EdgeS003G030082X + frequencyEdge 2 = q11EdgeS003G030082F02U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 2 + (5 : Int) * 316118710728845000) * (316118710728845000 : Int) = (1523028148814389981 : Int) * 316118710728845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G030082X + frequencyEdge 2) = N3.frac (1523028148814389981) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082F02U = N3.frac (1523028148814389981) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1523028148814389981 : Int) * 316118710728845000 = (1523028148814389981 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X + frequencyEdge 2) = q11EdgeS003G030082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082F02LogArgument_exact : q11EdgeS003G030082F02U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082F02LogArgument := by
  have hBridge1 : q11EdgeS003G030082F02U = N3.frac (1523028148814389981) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1523028148814389981 : Int) * (1523028148814389981 : Int) * (99931039272867182911115034025000000 : Int) = (2319614742080987633687601417153180361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082F02U * q11EdgeS003G030082F02U) = N3.frac (2319614742080987633687601417153180361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02U ^ 2) = (q11EdgeS003G030082F02U * q11EdgeS003G030082F02U) := pow_two q11EdgeS003G030082F02U
  have hBridge8 : (q11EdgeS003G030082F02U ^ 2) = N3.frac (2319614742080987633687601417153180361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2319614742080987633687601417153180361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (2337127503457944135305033057778180361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082F02U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (2337127503457944135305033057778180361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082F02LogArgument = N3.frac (2337127503457944135305033057778180361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2337127503457944135305033057778180361 : Int) * 99931039272867182911115034025000000 = (2337127503457944135305033057778180361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082F02U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082F02AtanArgument_exact : q11EdgeS003G030082F02U / q11EdgeS003G030082Y = q11EdgeS003G030082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G030082F02U = N3.frac (1523028148814389981) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1523028148814389981 : Int) * 63223742145769 * (132335790234375000 : Int) = (1523028148814389981 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082F02U / q11EdgeS003G030082Y) = N3.frac (1523028148814389981) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082F02AtanArgument = N3.frac (1523028148814389981) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1523028148814389981 : Int) * 132335790234375000 = (1523028148814389981 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082F02U / q11EdgeS003G030082Y) = q11EdgeS003G030082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082F02LogK : Int := 5
def q11EdgeS003G030082F02LogDown : Rat := ((401792526805 : Rat) / 549755813888)
def q11EdgeS003G030082F02LogUp : Rat := ((803585053611 : Rat) / 1099511627776)
def q11EdgeS003G030082F02LogY : Rat := ((-147963287083 : Rat) / 951548340693)
theorem q11EdgeS003G030082F02LogK_exact : logRed q11EdgeS003G030082F02LogArgument = q11EdgeS003G030082F02LogK := by
  have hBridge1 : q11EdgeS003G030082F02LogArgument = N3.frac (2337127503457944135305033057778180361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37591691919682712244210662930453241 : Int) * 2337127503457944135305033057778180361 + (-879172054311484011651669328203290879 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082F02LogArgument.num = (2337127503457944135305033057778180361 : Int) ∧ q11EdgeS003G030082F02LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (37591691919682712244210662930453241) (-879172054311484011651669328203290879) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 2337127503457944135305033057778180361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2337127503457944135305033057778180361 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2337127503457944135305033057778180361 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1598896628365874926577840544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2337127503457944135305033057778180361 : Int) * 1 * (1598896628365874926577840544400000000 : Int) = (2337127503457944135305033057778180361 : Int) * 99931039272867182911115034025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082F02LogArgument / pow2z (4 : Int)) = N3.frac (2337127503457944135305033057778180361) (1598896628365874926577840544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1598896628365874926577840544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1598896628365874926577840544399999999 rfl
  have hInt41 : (4 : Int) * 1598896628365874926577840544400000000 < (2337127503457944135305033057778180361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615795996910332699603736995734541082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G030082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (120 : Int) - 116 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G030082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2337127503457944135305033057778180361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G030082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G030082F02LogDown_exact : rdn (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK) = q11EdgeS003G030082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogArgument = N3.frac (2337127503457944135305033057778180361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3197793256731749853155681088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2337127503457944135305033057778180361 : Int) * 1 * (3197793256731749853155681088800000000 : Int) = (2337127503457944135305033057778180361 : Int) * 99931039272867182911115034025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK) = N3.frac (2337127503457944135305033057778180361) (3197793256731749853155681088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3197793256731749853155681088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (803585053610 : Int) * 3197793256731749853155681088800000000 ≤ (2337127503457944135305033057778180361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623525830492072223766576090425307136 rfl
  have hInt18 : (2337127503457944135305033057778180361 : Int) * 1099511627776 < ((803585053610 : Int)+1) * 3197793256731749853155681088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574267426239677629389104998374692863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK)) = N3.frac (803585053610) 1099511627776 := root129_rdn_cert (803585053610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F02LogDown = N3.frac (401792526805) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803585053610 : Int) * 549755813888 = (401792526805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK)) = q11EdgeS003G030082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F02LogUp_exact : rup (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK) = q11EdgeS003G030082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogArgument = N3.frac (2337127503457944135305033057778180361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3197793256731749853155681088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2337127503457944135305033057778180361 : Int) * 1 * (3197793256731749853155681088800000000 : Int) = (2337127503457944135305033057778180361 : Int) * 99931039272867182911115034025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK) = N3.frac (2337127503457944135305033057778180361) (3197793256731749853155681088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3197793256731749853155681088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((803585053611 : Int)-1) * 3197793256731749853155681088800000000 < (2337127503457944135305033057778180361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2623525830492072223766576090425307135 rfl
  have hInt18 : (2337127503457944135305033057778180361 : Int) * 1099511627776 ≤ (803585053611 : Int) * 3197793256731749853155681088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574267426239677629389104998374692864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK)) = N3.frac (803585053611) 1099511627776 := root129_rup_cert (803585053611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F02LogUp = N3.frac (803585053611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803585053611 : Int) * 1099511627776 = (803585053611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082F02LogArgument / pow2z q11EdgeS003G030082F02LogK)) = q11EdgeS003G030082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F02LogY_exact : logCoordinate q11EdgeS003G030082F02LogDown = q11EdgeS003G030082F02LogY := by
  have hBridge1 : q11EdgeS003G030082F02LogDown = N3.frac (401792526805) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((401792526805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-147963287083 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082F02LogDown - (1 : Rat)) = N3.frac (-147963287083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((401792526805 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (951548340693 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082F02LogDown + (1 : Rat)) = N3.frac (951548340693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-147963287083 : Int) * 549755813888 * (951548340693 : Int) = (-147963287083 : Int) * 549755813888 * (951548340693 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082F02LogDown - (1 : Rat)) / (q11EdgeS003G030082F02LogDown + (1 : Rat))) = N3.frac (-147963287083) (951548340693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082F02LogDown = ((q11EdgeS003G030082F02LogDown - (1 : Rat)) / (q11EdgeS003G030082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082F02LogDown = N3.frac (-147963287083) (951548340693) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt23 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-147963287083 : Int) * 951548340693 = (-147963287083 : Int) * 951548340693 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082F02LogDown = q11EdgeS003G030082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082F02LogH0 : Rat := ((78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516 : Rat) / 78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955)
def q11EdgeS003G030082F02LogH1 : Rat := ((29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049 : Rat) / 86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795)
def q11EdgeS003G030082F02LogH2 : Rat := ((19387984754567766558941669525854123381527889374493954913545855830143777056 : Rat) / 95263078601495010039587372155267257721568747744414683813598927750273441955)
def q11EdgeS003G030082F02LogH3 : Rat := ((3063691377391295544594271296263275958603111879597 : Rat) / 21042284858881714527181658374210503210993222631359)
def q11EdgeS003G030082F02LogH4 : Rat := ((376182403716713854398620 : Rat) / 3319962230477205865640913)
def q11EdgeS003G030082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F02LogP1 : Rat := ((21893134324406274648889 : Rat) / 905444244675601599720249)
def q11EdgeS003G030082F02LogP2 : Rat := ((479309330546496187897290687822401880228934321 : Rat) / 819829280216170695864220456138071553675060622001)
def q11EdgeS003G030082F02LogP3 : Rat := ((10493583556595688599166327525397344165551634592905397726202916619369 : Rat) / 742309703388272805503278224586498112116120112294140393352718917534598249)
def q11EdgeS003G030082F02LogP4 : Rat := ((229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041 : Rat) / 672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001)
def q11EdgeS003G030082F02LogP5 : Rat := ((5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449 : Rat) / 608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249)
def q11EdgeS003G030082F02LogP6 : Rat := ((110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161 : Rat) / 551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001)
theorem q11EdgeS003G030082F02LogH6_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 6 0 = q11EdgeS003G030082F02LogH6 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082F02LogH5_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 5 1 = q11EdgeS003G030082F02LogH5 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21893134324406274648889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 905444244675601599720249 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH6)) = q11EdgeS003G030082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 5 0 q11EdgeS003G030082F02LogH6 q11EdgeS003G030082F02LogH5 q11EdgeS003G030082F02LogH6_exact hBridge32
theorem q11EdgeS003G030082F02LogH4_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 4 2 = q11EdgeS003G030082F02LogH4 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH4 = N3.frac (376182403716713854398620) (3319962230477205865640913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9959886691431617596922739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21893134324406274648889 : Int) * (1 : Int) * (9959886691431617596922739 : Int) = (21893134324406274648889 : Int) * 905444244675601599720249 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH5) = N3.frac (21893134324406274648889) (9959886691431617596922739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9959886691431617596922739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3319962230477205865640913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9959886691431617596922739 + (21893134324406274648889 : Int) * 9) * (3319962230477205865640913 : Int) = (376182403716713854398620 : Int) * 9 * 9959886691431617596922739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH5)) = N3.frac (376182403716713854398620) (3319962230477205865640913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3319962230477205865640913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3319962230477205865640913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (376182403716713854398620 : Int) * 3319962230477205865640913 = (376182403716713854398620 : Int) * 3319962230477205865640913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH5)) = q11EdgeS003G030082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 4 1 q11EdgeS003G030082F02LogH5 q11EdgeS003G030082F02LogH4 q11EdgeS003G030082F02LogH5_exact hBridge32
theorem q11EdgeS003G030082F02LogH3_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 3 3 = q11EdgeS003G030082F02LogH3 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH3 = N3.frac (3063691377391295544594271296263275958603111879597) (21042284858881714527181658374210503210993222631359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F02LogH4 = N3.frac (376182403716713854398620) (3319962230477205865640913) := rfl
  have hInt19 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3319962230477205865640913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3006040694125959218168808339172929030141888947337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21893134324406274648889 : Int) * (376182403716713854398620 : Int) * (3006040694125959218168808339172929030141888947337 : Int) = (8235811895048046632208993870049561208746133180 : Int) * 905444244675601599720249 * 3319962230477205865640913 := rfl
  have hBridge23 : ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH4) = N3.frac (8235811895048046632208993870049561208746133180) (3006040694125959218168808339172929030141888947337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3006040694125959218168808339172929030141888947337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21042284858881714527181658374210503210993222631359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3006040694125959218168808339172929030141888947337 + (8235811895048046632208993870049561208746133180 : Int) * 7) * (21042284858881714527181658374210503210993222631359 : Int) = (3063691377391295544594271296263275958603111879597 : Int) * 7 * 3006040694125959218168808339172929030141888947337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH4)) = N3.frac (3063691377391295544594271296263275958603111879597) (21042284858881714527181658374210503210993222631359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21042284858881714527181658374210503210993222631359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21042284858881714527181658374210503210993222631359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3063691377391295544594271296263275958603111879597 : Int) * 21042284858881714527181658374210503210993222631359 = (3063691377391295544594271296263275958603111879597 : Int) * 21042284858881714527181658374210503210993222631359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH4)) = q11EdgeS003G030082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 3 2 q11EdgeS003G030082F02LogH4 q11EdgeS003G030082F02LogH3 q11EdgeS003G030082F02LogH4_exact hBridge32
theorem q11EdgeS003G030082F02LogH2_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 2 4 = q11EdgeS003G030082F02LogH2 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH2 = N3.frac (19387984754567766558941669525854123381527889374493954913545855830143777056) (95263078601495010039587372155267257721568747744414683813598927750273441955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F02LogH3 = N3.frac (3063691377391295544594271296263275958603111879597) (21042284858881714527181658374210503210993222631359) := rfl
  have hInt19 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21042284858881714527181658374210503210993222631359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19052615720299002007917474431053451544313749548882936762719785550054688391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21893134324406274648889 : Int) * (3063691377391295544594271296263275958603111879597 : Int) * (19052615720299002007917474431053451544313749548882936762719785550054688391 : Int) = (67073806853752910204839018960134367442827965122203630165214056017817733 : Int) * 905444244675601599720249 * 21042284858881714527181658374210503210993222631359 := rfl
  have hBridge23 : ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH3) = N3.frac (67073806853752910204839018960134367442827965122203630165214056017817733) (19052615720299002007917474431053451544313749548882936762719785550054688391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19052615720299002007917474431053451544313749548882936762719785550054688391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95263078601495010039587372155267257721568747744414683813598927750273441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19052615720299002007917474431053451544313749548882936762719785550054688391 + (67073806853752910204839018960134367442827965122203630165214056017817733 : Int) * 5) * (95263078601495010039587372155267257721568747744414683813598927750273441955 : Int) = (19387984754567766558941669525854123381527889374493954913545855830143777056 : Int) * 5 * 19052615720299002007917474431053451544313749548882936762719785550054688391 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH3)) = N3.frac (19387984754567766558941669525854123381527889374493954913545855830143777056) (95263078601495010039587372155267257721568747744414683813598927750273441955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95263078601495010039587372155267257721568747744414683813598927750273441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95263078601495010039587372155267257721568747744414683813598927750273441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19387984754567766558941669525854123381527889374493954913545855830143777056 : Int) * 95263078601495010039587372155267257721568747744414683813598927750273441955 = (19387984754567766558941669525854123381527889374493954913545855830143777056 : Int) * 95263078601495010039587372155267257721568747744414683813598927750273441955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH3)) = q11EdgeS003G030082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 2 3 q11EdgeS003G030082F02LogH3 q11EdgeS003G030082F02LogH2 q11EdgeS003G030082F02LogH3_exact hBridge32
theorem q11EdgeS003G030082F02LogH1_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 1 5 = q11EdgeS003G030082F02LogH1 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH1 = N3.frac (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049) (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F02LogH2 = N3.frac (19387984754567766558941669525854123381527889374493954913545855830143777056) (95263078601495010039587372155267257721568747744414683813598927750273441955) := rfl
  have hInt19 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95263078601495010039587372155267257721568747744414683813598927750273441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21893134324406274648889 : Int) * (19387984754567766558941669525854123381527889374493954913545855830143777056 : Int) * (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) = (424463754511293132534412538408032656531107037512671623092242994187430078247109946789814694090784 : Int) * 905444244675601599720249 * 95263078601495010039587372155267257721568747744414683813598927750273441955 := rfl
  have hBridge23 : ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH2) = N3.frac (424463754511293132534412538408032656531107037512671623092242994187430078247109946789814694090784) (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 + (424463754511293132534412538408032656531107037512671623092242994187430078247109946789814694090784 : Int) * 3) * (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) = (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049 : Int) * 3 * 86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH2)) = N3.frac (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049) (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049 : Int) * 86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 = (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049 : Int) * 86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH2)) = q11EdgeS003G030082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 1 4 q11EdgeS003G030082F02LogH2 q11EdgeS003G030082F02LogH1 q11EdgeS003G030082F02LogH2_exact hBridge32
theorem q11EdgeS003G030082F02LogH0_exact : hsum (q11EdgeS003G030082F02LogY ^ 2) 0 6 = q11EdgeS003G030082F02LogH0 := by
  have hBridge1 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt2 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge6 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge8 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F02LogH0 = N3.frac (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516) (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F02LogH1 = N3.frac (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049) (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795) := rfl
  have hInt19 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21893134324406274648889 : Int) * (29176265837778998110038561847070390723187233068167434449545406578777677604598403681869275473973049 : Int) * (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) = (638759907071081576608352155226427721286570629267615226832139721600025966573695063570739266387952052461219095540323792561 : Int) * 905444244675601599720249 * 86255406249803114932512447925987074199968378091964288479359490753770742579053881205238382339646795 := rfl
  have hBridge23 : ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH1) = N3.frac (638759907071081576608352155226427721286570629267615226832139721600025966573695063570739266387952052461219095540323792561) (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 + (638759907071081576608352155226427721286570629267615226832139721600025966573695063570739266387952052461219095540323792561 : Int) * 1) * (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) = (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516 : Int) * 1 * 78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH1)) = N3.frac (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516) (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516 : Int) * 78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 = (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516 : Int) * 78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F02LogY ^ 2) * q11EdgeS003G030082F02LogH1)) = q11EdgeS003G030082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 0 5 q11EdgeS003G030082F02LogH1 q11EdgeS003G030082F02LogH0 q11EdgeS003G030082F02LogH1_exact hBridge32
theorem q11EdgeS003G030082F02LogP0_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F02LogP0 := by
  have hBridge1 : q11EdgeS003G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082F02LogP1_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F02LogP1 := by
  have hBridge1 : q11EdgeS003G030082F02LogP1 = N3.frac (21893134324406274648889) (905444244675601599720249) := rfl
  have hBridge2 : q11EdgeS003G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt4 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge8 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge10 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21893134324406274648889 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 1 * 905444244675601599720249 := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogP0 * (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21893134324406274648889 : Int) * 905444244675601599720249 = (21893134324406274648889 : Int) * 905444244675601599720249 := rfl
  have hBridge19 : (q11EdgeS003G030082F02LogP0 * (q11EdgeS003G030082F02LogY ^ 2)) = q11EdgeS003G030082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 0 q11EdgeS003G030082F02LogP0 q11EdgeS003G030082F02LogP1 q11EdgeS003G030082F02LogP0_exact hBridge19
theorem q11EdgeS003G030082F02LogP2_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F02LogP2 := by
  have hBridge1 : q11EdgeS003G030082F02LogP2 = N3.frac (479309330546496187897290687822401880228934321) (819829280216170695864220456138071553675060622001) := rfl
  have hBridge2 : q11EdgeS003G030082F02LogP1 = N3.frac (21893134324406274648889) (905444244675601599720249) := rfl
  have hBridge3 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt4 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge8 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge10 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge9.trans hBridge8
  have hInt11 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (819829280216170695864220456138071553675060622001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21893134324406274648889 : Int) * (21893134324406274648889 : Int) * (819829280216170695864220456138071553675060622001 : Int) = (479309330546496187897290687822401880228934321 : Int) * 905444244675601599720249 * 905444244675601599720249 := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogP1 * (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (479309330546496187897290687822401880228934321) (819829280216170695864220456138071553675060622001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819829280216170695864220456138071553675060622001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (819829280216170695864220456138071553675060622001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (479309330546496187897290687822401880228934321 : Int) * 819829280216170695864220456138071553675060622001 = (479309330546496187897290687822401880228934321 : Int) * 819829280216170695864220456138071553675060622001 := rfl
  have hBridge19 : (q11EdgeS003G030082F02LogP1 * (q11EdgeS003G030082F02LogY ^ 2)) = q11EdgeS003G030082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 1 q11EdgeS003G030082F02LogP1 q11EdgeS003G030082F02LogP2 q11EdgeS003G030082F02LogP1_exact hBridge19
theorem q11EdgeS003G030082F02LogP3_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F02LogP3 := by
  have hBridge1 : q11EdgeS003G030082F02LogP3 = N3.frac (10493583556595688599166327525397344165551634592905397726202916619369) (742309703388272805503278224586498112116120112294140393352718917534598249) := rfl
  have hBridge2 : q11EdgeS003G030082F02LogP2 = N3.frac (479309330546496187897290687822401880228934321) (819829280216170695864220456138071553675060622001) := rfl
  have hBridge3 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt4 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge8 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge10 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge9.trans hBridge8
  have hInt11 : (819829280216170695864220456138071553675060622001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (742309703388272805503278224586498112116120112294140393352718917534598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (479309330546496187897290687822401880228934321 : Int) * (21893134324406274648889 : Int) * (742309703388272805503278224586498112116120112294140393352718917534598249 : Int) = (10493583556595688599166327525397344165551634592905397726202916619369 : Int) * 819829280216170695864220456138071553675060622001 * 905444244675601599720249 := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogP2 * (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (10493583556595688599166327525397344165551634592905397726202916619369) (742309703388272805503278224586498112116120112294140393352718917534598249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742309703388272805503278224586498112116120112294140393352718917534598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (742309703388272805503278224586498112116120112294140393352718917534598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10493583556595688599166327525397344165551634592905397726202916619369 : Int) * 742309703388272805503278224586498112116120112294140393352718917534598249 = (10493583556595688599166327525397344165551634592905397726202916619369 : Int) * 742309703388272805503278224586498112116120112294140393352718917534598249 := rfl
  have hBridge19 : (q11EdgeS003G030082F02LogP2 * (q11EdgeS003G030082F02LogY ^ 2)) = q11EdgeS003G030082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 2 q11EdgeS003G030082F02LogP2 q11EdgeS003G030082F02LogP3 q11EdgeS003G030082F02LogP2_exact hBridge19
theorem q11EdgeS003G030082F02LogP4_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F02LogP4 := by
  have hBridge1 : q11EdgeS003G030082F02LogP4 = N3.frac (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041) (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001) := rfl
  have hBridge2 : q11EdgeS003G030082F02LogP3 = N3.frac (10493583556595688599166327525397344165551634592905397726202916619369) (742309703388272805503278224586498112116120112294140393352718917534598249) := rfl
  have hBridge3 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt4 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge8 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge10 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge9.trans hBridge8
  have hInt11 : (742309703388272805503278224586498112116120112294140393352718917534598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10493583556595688599166327525397344165551634592905397726202916619369 : Int) * (21893134324406274648889 : Int) * (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 : Int) = (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041 : Int) * 742309703388272805503278224586498112116120112294140393352718917534598249 * 905444244675601599720249 := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogP3 * (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041) (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041 : Int) * 672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 = (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041 : Int) * 672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 := rfl
  have hBridge19 : (q11EdgeS003G030082F02LogP3 * (q11EdgeS003G030082F02LogY ^ 2)) = q11EdgeS003G030082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 3 q11EdgeS003G030082F02LogP3 q11EdgeS003G030082F02LogP4 q11EdgeS003G030082F02LogP3_exact hBridge19
theorem q11EdgeS003G030082F02LogP5_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F02LogP5 := by
  have hBridge1 : q11EdgeS003G030082F02LogP5 = N3.frac (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449) (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249) := rfl
  have hBridge2 : q11EdgeS003G030082F02LogP4 = N3.frac (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041) (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001) := rfl
  have hBridge3 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt4 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge8 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge10 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge9.trans hBridge8
  have hInt11 : (672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229737434348930343635867100177060057262772011931315512877637294940023486026257883331731041 : Int) * (21893134324406274648889 : Int) * (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 : Int) = (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449 : Int) * 672120048699764531941655438384314863895857491625695754384619408470940851265354918482377005244001 * 905444244675601599720249 := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogP4 * (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449) (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449 : Int) * 608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 = (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449 : Int) * 608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 := rfl
  have hBridge19 : (q11EdgeS003G030082F02LogP4 * (q11EdgeS003G030082F02LogY ^ 2)) = q11EdgeS003G030082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 4 q11EdgeS003G030082F02LogP4 q11EdgeS003G030082F02LogP5 q11EdgeS003G030082F02LogP4_exact hBridge19
theorem q11EdgeS003G030082F02LogP6_exact : (q11EdgeS003G030082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F02LogP6 := by
  have hBridge1 : q11EdgeS003G030082F02LogP6 = N3.frac (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161) (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001) := rfl
  have hBridge2 : q11EdgeS003G030082F02LogP5 = N3.frac (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449) (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249) := rfl
  have hBridge3 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hInt4 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge8 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge10 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge9.trans hBridge8
  have hInt11 : (608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5029672509545599994416288332062120038860501086296720119013316402652180753309250608944240051438518638194857463449 : Int) * (21893134324406274648889 : Int) * (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 : Int) = (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161 : Int) * 608567229826286859707538642175600246644082067645137510527368029166374109811845256038039108248367693725936016407585476249 * 905444244675601599720249 := rfl
  have hBridge15 : (q11EdgeS003G030082F02LogP5 * (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161) (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161 : Int) * 551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 = (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161 : Int) * 551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 := rfl
  have hBridge19 : (q11EdgeS003G030082F02LogP5 * (q11EdgeS003G030082F02LogY ^ 2)) = q11EdgeS003G030082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02LogY ^ 2) 5 q11EdgeS003G030082F02LogP5 q11EdgeS003G030082F02LogP6 q11EdgeS003G030082F02LogP5_exact hBridge19
def q11EdgeS003G030082F02LogPositive : QI := ⟨((1732938930057 : Rat) / 549755813888), ((3465877860257 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082F02LogPositive_exact : logPos q11EdgeS003G030082F02LogArgument q11EdgeS003G030082F02LogK = q11EdgeS003G030082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082F02LogArgument q11EdgeS003G030082F02LogK q11EdgeS003G030082F02LogDown q11EdgeS003G030082F02LogUp q11EdgeS003G030082F02LogY q11EdgeS003G030082F02LogH0 q11EdgeS003G030082F02LogP6 q11EdgeS003G030082F02LogPositive
    q11EdgeS003G030082F02LogDown_exact q11EdgeS003G030082F02LogUp_exact q11EdgeS003G030082F02LogY_exact q11EdgeS003G030082F02LogH0_exact q11EdgeS003G030082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02LogDown = N3.frac (401792526805) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082F02LogUp = N3.frac (803585053611) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082F02LogY = N3.frac (-147963287083) (951548340693) := rfl
  have hBridge7 : q11EdgeS003G030082F02LogH0 = N3.frac (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516) (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955) := rfl
  have hBridge8 : q11EdgeS003G030082F02LogP6 = N3.frac (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161) (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (401792526805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401792526804 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (951548340693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951548340692 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-147963287083 : Int) * 1 < (0 : Int) * 951548340693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147963287082 rfl
  have hBridge16 : q11EdgeS003G030082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082F02LogY) = N3.frac (147963287083) (951548340693) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-147963287083) (951548340693))
  have hInt18 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-147963287083 : Int) * (78738221068111228572409144567761792707277102643726929077844370131284703392427169588452424824928472747289674534513793244516 : Int) * (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) = (-11650366008305660609835206510614188081105577721706225876203066992530588967660205301985313096058367628047963823311898781661626923386828 : Int) * 951548340693 * 78099461161040146995800792412535364985990532014459313851012230409684677425853474524881685558540520694828455438973469451955 := rfl
  have hBridge22 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0) = N3.frac (-11650366008305660609835206510614188081105577721706225876203066992530588967660205301985313096058367628047963823311898781661626923386828) (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11650366008305660609835206510614188081105577721706225876203066992530588967660205301985313096058367628047963823311898781661626923386828 : Int) * (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) = (-23300732016611321219670413021228376162211155443412451752406133985061177935320410603970626192116735256095927646623797563323253846773656 : Int) * 1 * 74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) = N3.frac (-23300732016611321219670413021228376162211155443412451752406133985061177935320410603970626192116735256095927646623797563323253846773656) (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (524325683368094556546767026658459425129451484451990037927955824170240024934886752543236021495612027961926057382125504895426261943753412206551561040857478693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147963287083 : Int) * (110115295859255421313771744566016227825596175440367030400677605403601100498329910377335922588228688543454686792425775464204143625958161 : Int) * (524325683368094556546767026658459425129451484451990037927955824170240024934886752543236021495612027961926057382125504895426261943753412206551561040857478693 : Int) = (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * 951548340693 * 551023695744385551022986220331727943994483789718778524328929318304829376665866491358484785948112810852976612266501050902722434120547953833866001 := rfl
  have hBridge32 : ((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) = N3.frac (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363) (524325683368094556546767026658459425129451484451990037927955824170240024934886752543236021495612027961926057382125504895426261943753412206551561040857478693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (951548340693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-147963287083 : Int) * (-147963287083 : Int) * (905444244675601599720249 : Int) = (21893134324406274648889 : Int) * 951548340693 * 951548340693 := rfl
  have hBridge37 : (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) = N3.frac (21893134324406274648889) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082F02LogY ^ 2) = (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogY) := pow_two q11EdgeS003G030082F02LogY
  have hBridge39 : (q11EdgeS003G030082F02LogY ^ 2) = N3.frac (21893134324406274648889) (905444244675601599720249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 905444244675601599720249 - (21893134324406274648889 : Int) * 1) * (905444244675601599720249 : Int) = (883551110351195325071360 : Int) * 1 * 905444244675601599720249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2)) = N3.frac (883551110351195325071360) (905444244675601599720249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (524325683368094556546767026658459425129451484451990037927955824170240024934886752543236021495612027961926057382125504895426261943753412206551561040857478693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (905444244675601599720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (511647782234793413369394272149067743185767251762420484454415163250577874289906668147451492243171356950498351218649848825908095944677252609841056986976747520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (883551110351195325071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * 905444244675601599720249 * (511647782234793413369394272149067743185767251762420484454415163250577874289906668147451492243171356950498351218649848825908095944677252609841056986976747520 : Int) = (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * 524325683368094556546767026658459425129451484451990037927955824170240024934886752543236021495612027961926057382125504895426261943753412206551561040857478693 * (883551110351195325071360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))) = N3.frac (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363) (511647782234793413369394272149067743185767251762420484454415163250577874289906668147451492243171356950498351218649848825908095944677252609841056986976747520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (511647782234793413369394272149067743185767251762420484454415163250577874289906668147451492243171356950498351218649848825908095944677252609841056986976747520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * (255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 : Int) = (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * 1 * 511647782234793413369394272149067743185767251762420484454415163250577874289906668147451492243171356950498351218649848825908095944677252609841056986976747520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2)))) = N3.frac (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363) (255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G030082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G030082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((803585053611 : Int) * 549755813888 - (401792526805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G030082F02LogUp - q11EdgeS003G030082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (803585053610 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (401792526805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (803585053610 : Int) = (1 : Int) * 1099511627776 * (401792526805 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082F02LogUp - q11EdgeS003G030082F02LogDown) / q11EdgeS003G030082F02LogDown) = N3.frac (1) (803585053610) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23300732016611321219670413021228376162211155443412451752406133985061177935320410603970626192116735256095927646623797563323253846773656 : Int) * 255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 - (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * 74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815) * (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 : Int) = (-6176216294836336464430083567175991765350976311515788415048867689082260425523374945812481488052727892278002719612855536089282253256545843530952034377399973599 : Int) * 74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 * 255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) = N3.frac (-6176216294836336464430083567175991765350976311515788415048867689082260425523374945812481488052727892278002719612855536089282253256545843530952034377399973599) (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6176216294836336464430083567175991765350976311515788415048867689082260425523374945812481488052727892278002719612855536089282253256545843530952034377399973599 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520) * (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 : Int) = (1184337103111350625876691855881042578700085819360071865375534716751148275095850576985820471314794106320593139815269123289629306369036322654768327723371916517151470359289309 : Int) * 19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogK : Rat) * L2.lo)) = N3.frac (1184337103111350625876691855881042578700085819360071865375534716751148275095850576985820471314794106320593139815269123289629306369036322654768327723371916517151470359289309) (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23300732016611321219670413021228376162211155443412451752406133985061177935320410603970626192116735256095927646623797563323253846773656 : Int) * 255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 + (16293021133452491066473725662755204363395419762309860866063649046062021715049122891207415970650745839411778942469543444978935293445811946989734363 : Int) * 74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815) * (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 : Int) = (-6176216292327211209878399942939038013286674839552893771653149115708458472429823601694916562806785832797787860343441578948972562729789808340296994540980881697 : Int) * 74315412676805151131811052858922570885600421929367054778489999664784450401917828223499914435374213381968244199235295780257104334904815 * 255823891117396706684697136074533871592883625881210242227207581625288937144953334073725746121585678475249175609324924412954047972338626304920528493488373760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) = N3.frac (-6176216292327211209878399942939038013286674839552893771653149115708458472429823601694916562806785832797787860343441578948972562729789808340296994540980881697) (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (803585053610 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3939687923207909282944335895547821622530407838570637730298996757029449632032281344735376490272419448518837304383603835959492338774014845095776138799720955904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6176216292327211209878399942939038013286674839552893771653149115708458472429823601694916562806785832797787860343441578948972562729789808340296994540980881697 : Int) * 803585053610 + (1 : Int) * 19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520) * (3939687923207909282944335895547821622530407838570637730298996757029449632032281344735376490272419448518837304383603835959492338774014845095776138799720955904 : Int) = (-1235243258460539602354012835560600447089508027846580358382949576527878624567398829614648140036824257844159470790010107816220000362890962900595831368515967853 : Int) * 19698439616039546414721679477739108112652039192853188651494983785147248160161406723676882451362097242594186521918019179797461693870074225478880693998604779520 * 803585053610 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogUp - q11EdgeS003G030082F02LogDown) / q11EdgeS003G030082F02LogDown)) = N3.frac (-1235243258460539602354012835560600447089508027846580358382949576527878624567398829614648140036824257844159470790010107816220000362890962900595831368515967853) (3939687923207909282944335895547821622530407838570637730298996757029449632032281344735376490272419448518837304383603835959492338774014845095776138799720955904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3939687923207909282944335895547821622530407838570637730298996757029449632032281344735376490272419448518837304383603835959492338774014845095776138799720955904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1235243258460539602354012835560600447089508027846580358382949576527878624567398829614648140036824257844159470790010107816220000362890962900595831368515967853 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3939687923207909282944335895547821622530407838570637730298996757029449632032281344735376490272419448518837304383603835959492338774014845095776138799720955904) * (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 : Int) = (1184337103159675944265793105336555336229860381617296561796154299926943510652335862108977534392137353480085437520339914214105036960842374384484822970338669627300747158872611 : Int) * 3939687923207909282944335895547821622530407838570637730298996757029449632032281344735376490272419448518837304383603835959492338774014845095776138799720955904 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogUp - q11EdgeS003G030082F02LogDown) / q11EdgeS003G030082F02LogDown)) + ((q11EdgeS003G030082F02LogK : Rat) * L2.hi)) = N3.frac (1184337103159675944265793105336555336229860381617296561796154299926943510652335862108977534392137353480085437520339914214105036960842374384484822970338669627300747158872611) (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3465877860114 : Int) * 375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 ≤ (1184337103111350625876691855881042578700085819360071865375534716751148275095850576985820471314794106320593139815269123289629306369036322654768327723371916517151470359289309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355810409283739578331445754235148861871793826951220437378656863447064438999229701986256495629610135594081625749010549891358110323168254170862288412208197494003701104246784 rfl
  have hInt115 : (1184337103111350625876691855881042578700085819360071865375534716751148275095850576985820471314794106320593139815269123289629306369036322654768327723371916517151470359289309 : Int) * 1099511627776 < ((3465877860114 : Int)+1) * 375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19907509418186584669074560510546407000506114929066516575944115120960161223575449451061971536567561446365352284398934586590301501441010688888091035702202505996298895753215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogK : Rat) * L2.lo))) = N3.frac (3465877860114) 1099511627776 := root129_rdn_cert (3465877860114 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3465877860257 : Int)-1) * 375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 < (1184337103159675944265793105336555336229860381617296561796154299926943510652335862108977534392137353480085437520339914214105036960842374384484822970338669627300747158872611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138115438404405358763826788643250415764180857573351643906560916764060246514797254168215627847241695287385243686942176426195376256896724076490245502673357753031801633243135 rfl
  have hInt119 : (1184337103159675944265793105336555336229860381617296561796154299926943510652335862108977534392137353480085437520339914214105036960842374384484822970338669627300747158872611 : Int) * 1099511627776 ≤ (3465877860257 : Int) * 375717918701926163000520314745695268872299941880286953954600978568024600222805151437318467166177697040446978033409484477948411824609264859750379447910400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237602480297520804236693526102444853108119084306935310048040061803964353708007897269102839318936001753061734346467308051753035567712540783260133945237042246968198366756864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogUp - q11EdgeS003G030082F02LogDown) / q11EdgeS003G030082F02LogDown)) + ((q11EdgeS003G030082F02LogK : Rat) * L2.hi))) = N3.frac (3465877860257) 1099511627776 := root129_rup_cert (3465877860257 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082F02LogPositive.lo = N3.frac (1732938930057) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G030082F02LogPositive.hi = N3.frac (3465877860257) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3465877860114 : Int) * 549755813888 = (1732938930057 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogK : Rat) * L2.lo))) = q11EdgeS003G030082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3465877860257 : Int) * 1099511627776 = (3465877860257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082F02LogY * q11EdgeS003G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F02LogY) * q11EdgeS003G030082F02LogP6) / ((1 : Rat) - (q11EdgeS003G030082F02LogY ^ 2))))) + ((q11EdgeS003G030082F02LogUp - q11EdgeS003G030082F02LogDown) / q11EdgeS003G030082F02LogDown)) + ((q11EdgeS003G030082F02LogK : Rat) * L2.hi))) = q11EdgeS003G030082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082F02LogValue : QI := ⟨((1732938930057 : Rat) / 549755813888), ((3465877860257 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082F02LogValue_exact : logI q11EdgeS003G030082F02LogArgument = q11EdgeS003G030082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082F02LogArgument q11EdgeS003G030082F02LogK q11EdgeS003G030082F02LogPositive q11EdgeS003G030082F02LogValue q11EdgeS003G030082F02LogK_exact q11EdgeS003G030082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02LogArgument = N3.frac (2337127503457944135305033057778180361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (2337127503457944135305033057778180361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2337127503457944135305033057778180360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F02LogPositive.lo = N3.frac (1732938930057) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082F02LogPositive.hi = N3.frac (3465877860257) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G030082F02LogValue.lo = N3.frac (1732938930057) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082F02LogValue.hi = N3.frac (3465877860257) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1732938930057 : Int) * 549755813888 = (1732938930057 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082F02LogPositive.lo = q11EdgeS003G030082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3465877860257 : Int) * 1099511627776 = (3465877860257 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G030082F02LogPositive.hi = q11EdgeS003G030082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082F02AtanMagnitude : Rat := ((1523028148814389981 : Rat) / 132335790234375000)
def q11EdgeS003G030082F02AtanReduced : Rat := ((132335790234375000 : Rat) / 1523028148814389981)
def q11EdgeS003G030082F02AtanRatio : Rat := ((132335790234375000 : Rat) / 1523028148814389981)
def q11EdgeS003G030082F02AtanDown : Rat := ((23884118663 : Rat) / 274877906944)
def q11EdgeS003G030082F02AtanUp : Rat := ((95536474653 : Rat) / 1099511627776)
def q11EdgeS003G030082F02AtanIndex : Nat := 0
theorem q11EdgeS003G030082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082F02AtanArgument = q11EdgeS003G030082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082F02AtanArgument = N3.frac (1523028148814389981) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (1523028148814389981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1523028148814389981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082F02AtanMagnitude = N3.frac (1523028148814389981) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1523028148814389981 : Int) * 132335790234375000 = (1523028148814389981 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082F02AtanArgument = q11EdgeS003G030082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082F02AtanMagnitude = q11EdgeS003G030082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G030082F02AtanMagnitude = N3.frac (1523028148814389981) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (1 : Int) * 132335790234375000 < (1523028148814389981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390692358580014980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132335790234375000 * (1523028148814389981 : Int) = (132335790234375000 : Int) * 1 * (1523028148814389981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082F02AtanMagnitude) = N3.frac (132335790234375000) (1523028148814389981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082F02AtanReduced = N3.frac (132335790234375000) (1523028148814389981) := rfl
  have hInt14 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132335790234375000 : Int) * 1523028148814389981 = (132335790234375000 : Int) * 1523028148814389981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082F02AtanMagnitude) = q11EdgeS003G030082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082F02AtanIndex_exact : atIdx q11EdgeS003G030082F02AtanReduced = q11EdgeS003G030082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G030082F02AtanReduced = N3.frac (132335790234375000) (1523028148814389981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1523028148814389981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1523028148814389980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (132335790234375000 : Int) * 8 < (1 : Int) * 1523028148814389981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464341826939389980 rfl
  have hBridge13 : q11EdgeS003G030082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G030082F02AtanIndex]
theorem q11EdgeS003G030082F02AtanRatio_exact : (q11EdgeS003G030082F02AtanReduced - (q11EdgeS003G030082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082F02AtanReduced * ((q11EdgeS003G030082F02AtanIndex : Rat) / 4)) = q11EdgeS003G030082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G030082F02AtanReduced = N3.frac (132335790234375000) (1523028148814389981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G030082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G030082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G030082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132335790234375000 : Int) * 1 - (0 : Int) * 1523028148814389981) * (1523028148814389981 : Int) = (132335790234375000 : Int) * 1523028148814389981 * 1 := rfl
  have hBridge16 : (q11EdgeS003G030082F02AtanReduced - ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (132335790234375000) (1523028148814389981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132335790234375000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1523028148814389981 * 1 := rfl
  have hBridge22 : (q11EdgeS003G030082F02AtanReduced * ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082F02AtanReduced * ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (132335790234375000 : Int) * 1 * (1523028148814389981 : Int) = (132335790234375000 : Int) * 1523028148814389981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F02AtanReduced - ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F02AtanReduced * ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (132335790234375000) (1523028148814389981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082F02AtanRatio = N3.frac (132335790234375000) (1523028148814389981) := rfl
  have hInt35 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1523028148814389981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (132335790234375000 : Int) * 1523028148814389981 = (132335790234375000 : Int) * 1523028148814389981 := rfl
  have hBridge38 : ((q11EdgeS003G030082F02AtanReduced - ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F02AtanReduced * ((q11EdgeS003G030082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082F02AtanDown_exact : rdn q11EdgeS003G030082F02AtanRatio = q11EdgeS003G030082F02AtanDown := by
  have hBridge1 : q11EdgeS003G030082F02AtanRatio = N3.frac (132335790234375000) (1523028148814389981) := rfl
  have hInt2 : 0 < (1523028148814389981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95536474652 : Int) * 1523028148814389981 ≤ (132335790234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132488527350738388 rfl
  have hInt4 : (132335790234375000 : Int) * 1099511627776 < ((95536474652 : Int)+1) * 1523028148814389981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390539621463651592 rfl
  have hBridge5 : (rdn q11EdgeS003G030082F02AtanRatio) = N3.frac (95536474652) 1099511627776 := root129_rdn_cert (95536474652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95536474652 : Int) * 274877906944 = (23884118663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082F02AtanRatio) = q11EdgeS003G030082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082F02AtanUp_exact : rup q11EdgeS003G030082F02AtanRatio = q11EdgeS003G030082F02AtanUp := by
  have hBridge1 : q11EdgeS003G030082F02AtanRatio = N3.frac (132335790234375000) (1523028148814389981) := rfl
  have hInt2 : 0 < (1523028148814389981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95536474653 : Int)-1) * 1523028148814389981 < (132335790234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132488527350738387 rfl
  have hInt4 : (132335790234375000 : Int) * 1099511627776 ≤ (95536474653 : Int) * 1523028148814389981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1390539621463651593 rfl
  have hBridge5 : (rup q11EdgeS003G030082F02AtanRatio) = N3.frac (95536474653) 1099511627776 := root129_rup_cert (95536474653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F02AtanUp = N3.frac (95536474653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95536474653 : Int) * 1099511627776 = (95536474653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082F02AtanRatio) = q11EdgeS003G030082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082F02AtanH0 : Rat := ((8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G030082F02AtanH1 : Rat := ((37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G030082F02AtanH2 : Rat := ((297329229805012825998981951688149504261295267709803795888468374995919253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G030082F02AtanH3 : Rat := ((561891728164045316546535923330895017933107808479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G030082F02AtanH4 : Rat := ((826002440866283173442375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G030082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F02AtanP1 : Rat := ((570451124308264907569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G030082F02AtanP2 : Rat := ((325414485224563502120011568350524113489761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G030082F02AtanP3 : Rat := ((185633058962547508403100766247955608192122766578990840692901009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G030082F02AtanP4 : Rat := ((105894587193967657834788711902060647895719150635534863692343493248278849453851837121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G030082F02AtanP5 : Rat := ((60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G030082F02AtanP6 : Rat := ((34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G030082F02AtanH6_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 6 0 = q11EdgeS003G030082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082F02AtanH5_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 5 1 = q11EdgeS003G030082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-570451124308264907569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH6)) = q11EdgeS003G030082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F02AtanDown ^ 2) 5 0 q11EdgeS003G030082F02AtanH6 q11EdgeS003G030082F02AtanH5 q11EdgeS003G030082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5aa0508816d7a49 : q11EdgeS003G030082F02AtanH4 = N3.frac (826002440866283173442375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanH4_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 4 2 = q11EdgeS003G030082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH4 = N3.frac (826002440866283173442375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5aa0508816d7a49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-570451124308264907569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-570451124308264907569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH5) = N3.frac (-570451124308264907569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-570451124308264907569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826002440866283173442375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH5)) = N3.frac (826002440866283173442375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826002440866283173442375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826002440866283173442375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH5)) = q11EdgeS003G030082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F02AtanDown ^ 2) 4 1 q11EdgeS003G030082F02AtanH5 q11EdgeS003G030082F02AtanH4 q11EdgeS003G030082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5dbeacb188b67fe5 : q11EdgeS003G030082F02AtanH3 = N3.frac (561891728164045316546535923330895017933107808479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanH3_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 3 3 = q11EdgeS003G030082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH3 = N3.frac (561891728164045316546535923330895017933107808479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5dbeacb188b67fe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F02AtanH4 = N3.frac (826002440866283173442375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5aa0508816d7a49
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-570451124308264907569 : Int) * (826002440866283173442375 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-471194021073542336077902938729293724922836375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH4) = N3.frac (-471194021073542336077902938729293724922836375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-471194021073542336077902938729293724922836375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561891728164045316546535923330895017933107808479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH4)) = N3.frac (561891728164045316546535923330895017933107808479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561891728164045316546535923330895017933107808479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561891728164045316546535923330895017933107808479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH4)) = q11EdgeS003G030082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F02AtanDown ^ 2) 3 2 q11EdgeS003G030082F02AtanH4 q11EdgeS003G030082F02AtanH3 q11EdgeS003G030082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b2dfc8a5525841b : q11EdgeS003G030082F02AtanH2 = N3.frac (297329229805012825998981951688149504261295267709803795888468374995919253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanH2_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 2 4 = q11EdgeS003G030082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH2 = N3.frac (297329229805012825998981951688149504261295267709803795888468374995919253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0b2dfc8a5525841b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F02AtanH3 = N3.frac (561891728164045316546535923330895017933107808479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5dbeacb188b67fe5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-570451124308264907569 : Int) * (561891728164045316546535923330895017933107808479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-320531768070693608857182319344832129598677929465214356401691089477551 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH3) = N3.frac (-320531768070693608857182319344832129598677929465214356401691089477551) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-320531768070693608857182319344832129598677929465214356401691089477551 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297329229805012825998981951688149504261295267709803795888468374995919253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH3)) = N3.frac (297329229805012825998981951688149504261295267709803795888468374995919253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297329229805012825998981951688149504261295267709803795888468374995919253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297329229805012825998981951688149504261295267709803795888468374995919253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH3)) = q11EdgeS003G030082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F02AtanDown ^ 2) 2 3 q11EdgeS003G030082F02AtanH3 q11EdgeS003G030082F02AtanH2 q11EdgeS003G030082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63a1c94058ce1047 : q11EdgeS003G030082F02AtanH1 = N3.frac (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanH1_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 1 5 = q11EdgeS003G030082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH1 = N3.frac (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63a1c94058ce1047
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F02AtanH2 = N3.frac (297329229805012825998981951688149504261295267709803795888468374995919253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0b2dfc8a5525841b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-570451124308264907569 : Int) * (297329229805012825998981951688149504261295267709803795888468374995919253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-169611793431980034968939915895654233611145305604699838508823140609559679138187051278232525957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH2) = N3.frac (-169611793431980034968939915895654233611145305604699838508823140609559679138187051278232525957) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-169611793431980034968939915895654233611145305604699838508823140609559679138187051278232525957 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH2)) = N3.frac (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH2)) = q11EdgeS003G030082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F02AtanDown ^ 2) 1 4 q11EdgeS003G030082F02AtanH2 q11EdgeS003G030082F02AtanH1 q11EdgeS003G030082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3932540f5148857 : q11EdgeS003G030082F02AtanH0 = N3.frac (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanH0_exact : hsum (-q11EdgeS003G030082F02AtanDown ^ 2) 0 6 = q11EdgeS003G030082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge8 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (-570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F02AtanH0 = N3.frac (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3932540f5148857
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F02AtanH1 = N3.frac (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63a1c94058ce1047
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-570451124308264907569 : Int) * (37474813049229322839271936405909654182619990609341802073247052363459406740488275278990950982523 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-21377549237174904328207779716140306590350260519938581544309709954459670268008229953661995322615522898066862329416587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH1) = N3.frac (-21377549237174904328207779716140306590350260519938581544309709954459670268008229953661995322615522898066862329416587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-21377549237174904328207779716140306590350260519938581544309709954459670268008229953661995322615522898066862329416587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH1)) = N3.frac (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F02AtanDown ^ 2)) * q11EdgeS003G030082F02AtanH1)) = q11EdgeS003G030082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F02AtanDown ^ 2) 0 5 q11EdgeS003G030082F02AtanH1 q11EdgeS003G030082F02AtanH0 q11EdgeS003G030082F02AtanH1_exact hBridge33
theorem q11EdgeS003G030082F02AtanP0_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9362541fccce43bd : q11EdgeS003G030082F02AtanP1 = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanP1_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP1 = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9362541fccce43bd
  have hBridge2 : q11EdgeS003G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge10 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (570451124308264907569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02AtanP0 * (q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570451124308264907569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (570451124308264907569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F02AtanP0 * (q11EdgeS003G030082F02AtanDown ^ 2)) = q11EdgeS003G030082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02AtanDown ^ 2) 0 q11EdgeS003G030082F02AtanP0 q11EdgeS003G030082F02AtanP1 q11EdgeS003G030082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_892d5b33c44bed6b : q11EdgeS003G030082F02AtanP2 = N3.frac (325414485224563502120011568350524113489761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanP2_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP2 = N3.frac (325414485224563502120011568350524113489761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_892d5b33c44bed6b
  have hBridge2 : q11EdgeS003G030082F02AtanP1 = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9362541fccce43bd
  have hBridge3 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge10 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570451124308264907569 : Int) * (570451124308264907569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (325414485224563502120011568350524113489761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02AtanP1 * (q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (325414485224563502120011568350524113489761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325414485224563502120011568350524113489761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (325414485224563502120011568350524113489761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F02AtanP1 * (q11EdgeS003G030082F02AtanDown ^ 2)) = q11EdgeS003G030082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02AtanDown ^ 2) 1 q11EdgeS003G030082F02AtanP1 q11EdgeS003G030082F02AtanP2 q11EdgeS003G030082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7810f9cecbd8c7f : q11EdgeS003G030082F02AtanP3 = N3.frac (185633058962547508403100766247955608192122766578990840692901009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanP3_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP3 = N3.frac (185633058962547508403100766247955608192122766578990840692901009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a7810f9cecbd8c7f
  have hBridge2 : q11EdgeS003G030082F02AtanP2 = N3.frac (325414485224563502120011568350524113489761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_892d5b33c44bed6b
  have hBridge3 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge10 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325414485224563502120011568350524113489761 : Int) * (570451124308264907569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (185633058962547508403100766247955608192122766578990840692901009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02AtanP2 * (q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (185633058962547508403100766247955608192122766578990840692901009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185633058962547508403100766247955608192122766578990840692901009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (185633058962547508403100766247955608192122766578990840692901009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F02AtanP2 * (q11EdgeS003G030082F02AtanDown ^ 2)) = q11EdgeS003G030082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02AtanDown ^ 2) 2 q11EdgeS003G030082F02AtanP2 q11EdgeS003G030082F02AtanP3 q11EdgeS003G030082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ef2e5186b25b81f : q11EdgeS003G030082F02AtanP4 = N3.frac (105894587193967657834788711902060647895719150635534863692343493248278849453851837121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanP4_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP4 = N3.frac (105894587193967657834788711902060647895719150635534863692343493248278849453851837121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3ef2e5186b25b81f
  have hBridge2 : q11EdgeS003G030082F02AtanP3 = N3.frac (185633058962547508403100766247955608192122766578990840692901009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a7810f9cecbd8c7f
  have hBridge3 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge10 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185633058962547508403100766247955608192122766578990840692901009 : Int) * (570451124308264907569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (105894587193967657834788711902060647895719150635534863692343493248278849453851837121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02AtanP3 * (q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (105894587193967657834788711902060647895719150635534863692343493248278849453851837121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105894587193967657834788711902060647895719150635534863692343493248278849453851837121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (105894587193967657834788711902060647895719150635534863692343493248278849453851837121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F02AtanP3 * (q11EdgeS003G030082F02AtanDown ^ 2)) = q11EdgeS003G030082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02AtanDown ^ 2) 3 q11EdgeS003G030082F02AtanP3 q11EdgeS003G030082F02AtanP4 q11EdgeS003G030082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4f459be122c11f3e : q11EdgeS003G030082F02AtanP5 = N3.frac (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanP5_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP5 = N3.frac (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f459be122c11f3e
  have hBridge2 : q11EdgeS003G030082F02AtanP4 = N3.frac (105894587193967657834788711902060647895719150635534863692343493248278849453851837121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3ef2e5186b25b81f
  have hBridge3 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge10 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105894587193967657834788711902060647895719150635534863692343493248278849453851837121 : Int) * (570451124308264907569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02AtanP4 * (q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F02AtanP4 * (q11EdgeS003G030082F02AtanDown ^ 2)) = q11EdgeS003G030082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02AtanDown ^ 2) 4 q11EdgeS003G030082F02AtanP4 q11EdgeS003G030082F02AtanP5 q11EdgeS003G030082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4e3e741a2ab61b57 : q11EdgeS003G030082F02AtanP6 = N3.frac (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanP6_exact : (q11EdgeS003G030082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G030082F02AtanP6 = N3.frac (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4e3e741a2ab61b57
  have hBridge2 : q11EdgeS003G030082F02AtanP5 = N3.frac (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f459be122c11f3e
  have hBridge3 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23884118663 : Int) * (23884118663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570451124308264907569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F02AtanDown ^ 2) = (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanDown) := pow_two q11EdgeS003G030082F02AtanDown
  have hBridge10 : (q11EdgeS003G030082F02AtanDown ^ 2) = N3.frac (570451124308264907569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60407686322958441564908478123859235455414520072572295655930478280564361735555821710368676705125908068849 : Int) * (570451124308264907569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F02AtanP5 * (q11EdgeS003G030082F02AtanDown ^ 2)) = N3.frac (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F02AtanP5 * (q11EdgeS003G030082F02AtanDown ^ 2)) = q11EdgeS003G030082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F02AtanDown ^ 2) 5 q11EdgeS003G030082F02AtanP5 q11EdgeS003G030082F02AtanP6 q11EdgeS003G030082F02AtanP5_exact hBridge19
def q11EdgeS003G030082F02AtanSeries : QI := ⟨((199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Rat) / (45045 * 2 ^ 494)), ((199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G030082F02AtanShifted : QI := ⟨((199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Rat) / (45045 * 2 ^ 494)), ((199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G030082F02AtanPositive : QI := ⟨((65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813 : Rat) / (859165191650390625 * 2 ^ 494)), ((65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G030082F02AtanValue : QI := ⟨((815905848587 : Rat) / 549755813888), ((203976462147 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ee31ec41febb1d45 : q11EdgeS003G030082F02AtanSeries.lo = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_679248d5b3c10e73 : q11EdgeS003G030082F02AtanSeries.hi = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanSeries_exact : atser q11EdgeS003G030082F02AtanRatio = q11EdgeS003G030082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082F02AtanRatio q11EdgeS003G030082F02AtanDown q11EdgeS003G030082F02AtanUp q11EdgeS003G030082F02AtanH0 q11EdgeS003G030082F02AtanP6 q11EdgeS003G030082F02AtanSeries
    q11EdgeS003G030082F02AtanDown_exact q11EdgeS003G030082F02AtanUp_exact q11EdgeS003G030082F02AtanH0_exact q11EdgeS003G030082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02AtanDown = N3.frac (23884118663) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G030082F02AtanUp = N3.frac (95536474653) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082F02AtanH0 = N3.frac (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3932540f5148857
  have hBridge7 : q11EdgeS003G030082F02AtanP6 = N3.frac (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4e3e741a2ab61b57
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23884118663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23884118663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23884118663 : Int) * (8511619417669504500080971841971211058072230775240234712483242580402504450871856443080740040500899020564118511821403253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (203292528185913404396346424582002088740814943860958248204921453189347734607009073093641500417178898165333883736337363557826210739 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanH0) = N3.frac (203292528185913404396346424582002088740814943860958248204921453189347734607009073093641500417178898165333883736337363557826210739) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23884118663 : Int) * (34459632579792639836794289774519711806117790612549792278937852493451076620238544278990009881218334432814062955626928273218081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) = N3.frac (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) / (13 : Rat)) = N3.frac (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((203292528185913404396346424582002088740814943860958248204921453189347734607009073093641500417178898165333883736337363557826210739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanH0) - ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) / (13 : Rat))) = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((203292528185913404396346424582002088740814943860958248204921453189347734607009073093641500417178898165333883736337363557826210739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (823037953619148225796015770495436310609879360345526695786152864555975944382882378925777173794561234604549880647346058435730331481145703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (199684538835184792541823455762480591129706731366799118796169888797567876136647068632424333007037699383604531886160069309663569354008029968182879866780447 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanH0) + ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) / (13 : Rat))) = N3.frac (199684538835184792541823455762480591129706731366799118796169888797567876136647068632424333007037699383604531886160069309663569354008029968182879866780447) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95536474653 : Int) * 274877906944 - (23884118663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G030082F02AtanUp - q11EdgeS003G030082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((199684538835184792541823455762480591129706731366799118796169888797567876136647068632424333007037699383604531886160069309663569354008029968182879866780447 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanH0) + ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F02AtanUp - q11EdgeS003G030082F02AtanDown)) = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082F02AtanSeries.lo = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ee31ec41febb1d45
  have hBridge52 : q11EdgeS003G030082F02AtanSeries.hi = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_679248d5b3c10e73
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanH0) - ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) / (13 : Rat))) = q11EdgeS003G030082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanH0) + ((q11EdgeS003G030082F02AtanDown * q11EdgeS003G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F02AtanUp - q11EdgeS003G030082F02AtanDown)) = q11EdgeS003G030082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f32a468c2f00c607 : q11EdgeS003G030082F02AtanShifted.lo = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8145c5d968293ac1 : q11EdgeS003G030082F02AtanShifted.hi = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanShifted_exact : atanS q11EdgeS003G030082F02AtanReduced = q11EdgeS003G030082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082F02AtanReduced q11EdgeS003G030082F02AtanRatio q11EdgeS003G030082F02AtanIndex q11EdgeS003G030082F02AtanSeries q11EdgeS003G030082F02AtanShifted
    q11EdgeS003G030082F02AtanIndex_exact q11EdgeS003G030082F02AtanRatio_exact q11EdgeS003G030082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02AtanSeries.lo = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ee31ec41febb1d45
  have hBridge5 : q11EdgeS003G030082F02AtanSeries.hi = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_679248d5b3c10e73
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G030082F02AtanSeries.lo) = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G030082F02AtanSeries.hi) = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G030082F02AtanShifted.lo = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f32a468c2f00c607
  have hBridge17 : q11EdgeS003G030082F02AtanShifted.hi = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8145c5d968293ac1
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G030082F02AtanSeries.lo) = q11EdgeS003G030082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G030082F02AtanSeries.hi) = q11EdgeS003G030082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G030082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eaed05b84bc72e64 : q11EdgeS003G030082F02AtanPositive.lo = N3.frac (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b541a349b0d754c : q11EdgeS003G030082F02AtanPositive.hi = N3.frac (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F02AtanPositive_exact : atanP q11EdgeS003G030082F02AtanMagnitude = q11EdgeS003G030082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082F02AtanMagnitude q11EdgeS003G030082F02AtanReduced q11EdgeS003G030082F02AtanShifted q11EdgeS003G030082F02AtanPositive
    q11EdgeS003G030082F02AtanReduced_exact q11EdgeS003G030082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02AtanMagnitude = N3.frac (1523028148814389981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (1 : Int) * 132335790234375000 < (1523028148814389981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390692358580014980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082F02AtanShifted.lo = N3.frac (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f32a468c2f00c607
  have hBridge24 : q11EdgeS003G030082F02AtanShifted.hi = N3.frac (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8145c5d968293ac1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (199684538837280181363320774955107425748990901878796544402068144287192178602060950023340685612236309039886226594043880367951841993049058200525980486269727 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F02AtanShifted.hi) = N3.frac (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (199684538835179088888804875065275824740417197993166592332202694297566078097295695719129759632151743747790135576804259778990683245823070356985715527058657 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F02AtanShifted.lo) = N3.frac (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082F02AtanPositive.lo = N3.frac (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eaed05b84bc72e64
  have hBridge46 : q11EdgeS003G030082F02AtanPositive.hi = N3.frac (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b541a349b0d754c
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F02AtanShifted.hi) = q11EdgeS003G030082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F02AtanShifted.lo) = q11EdgeS003G030082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082F02AtanValue_exact : atanI q11EdgeS003G030082F02AtanArgument = q11EdgeS003G030082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082F02AtanArgument q11EdgeS003G030082F02AtanMagnitude q11EdgeS003G030082F02AtanPositive q11EdgeS003G030082F02AtanValue
    q11EdgeS003G030082F02AtanMagnitude_exact q11EdgeS003G030082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02AtanArgument = N3.frac (1523028148814389981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (1523028148814389981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1523028148814389981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F02AtanPositive.lo = N3.frac (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eaed05b84bc72e64
  have hBridge10 : q11EdgeS003G030082F02AtanPositive.hi = N3.frac (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b541a349b0d754c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1631811697174 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4284404640926050273788448649445242168765054518873094251421848344452743829533913853598013935397559464581161115258480957899116874693732961492937419931384978296052645888 rfl
  have hInt13 : (65217590123122643736743079627015325224804553514443721394880253682239613566194509185729102968518659393880978154528058350251130541277581819664649656017090950439825414813 : Int) * 1099511627776 < ((1631811697174 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39659083936881409120769066105565125406999196523734288714344003295023778037696193133376732443507126735698340169855194457202587520454248542138887885668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G030082F02AtanPositive.lo) = N3.frac (1631811697174) 1099511627776 := root129_rdn_cert (1631811697174 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1631811697176 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4404019155860159018537865617883259522239991433413606407533299842493978001128069570351499699008059058533973764074519454226266724390226315760904138026226466087675887615 rfl
  have hInt17 : (65217590123162718895549602411430996757322951590187728312216652642638084832081635683310391484152199250945980575563657308233140969365022828643620873290283212389136885091 : Int) * 1099511627776 ≤ (1631811697176 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39539469421947300376019649137127108053524259609193776558232551796982543866102037416623246679896627141745527521039155960875437670757755187870921167573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G030082F02AtanPositive.hi) = N3.frac (1631811697176) 1099511627776 := root129_rup_cert (1631811697176 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082F02AtanValue.lo = N3.frac (815905848587) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G030082F02AtanValue.hi = N3.frac (203976462147) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631811697174 : Int) * 549755813888 = (815905848587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082F02AtanPositive.lo) = q11EdgeS003G030082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631811697176 : Int) * 137438953472 = (203976462147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082F02AtanPositive.hi) = q11EdgeS003G030082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082F02 : EV := ⟨⟨((933727316661 : Rat) / 274877906944), ((1867454633495 : Rat) / 549755813888)⟩, ⟨((1732938930057 : Rat) / 1099511627776), ((3465877860257 : Rat) / 2199023255552)⟩, ⟨((815905848587 : Rat) / 549755813888), ((203976462147 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G030082F02AtU_exact : edge q11EdgeS003G030082F02U q11EdgeS003G030082Y = q11EdgeS003G030082F02 := by
  refine q11Edge082_exact q11EdgeS003G030082F02U q11EdgeS003G030082Y q11EdgeS003G030082F02LogArgument q11EdgeS003G030082F02AtanArgument q11EdgeS003G030082F02LogValue q11EdgeS003G030082F02AtanValue q11EdgeS003G030082F02
    q11EdgeS003G030082F02LogArgument_exact q11EdgeS003G030082F02AtanArgument_exact q11EdgeS003G030082F02LogValue_exact q11EdgeS003G030082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F02U = N3.frac (1523028148814389981) (316118710728845000) := rfl
  have hBridge5 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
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
  have hInt17 : 0 < (316118710728845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316118710728844999 rfl
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (1523028148814389981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1523028148814389981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082F02LogValue.lo = N3.frac (1732938930057) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082F02LogValue.hi = N3.frac (3465877860257) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1732938930057 : Int) * (1099511627776 : Int) = (1732938930057 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) = N3.frac (1732938930057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3465877860257 : Int) * (2199023255552 : Int) = (3465877860257 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) = N3.frac (3465877860257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082F02AtanValue.lo = N3.frac (815905848587) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G030082F02AtanValue.hi = N3.frac (203976462147) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1732938930057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (633427302281 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) - (1 : Rat)) = N3.frac (633427302281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1523028148814389981 : Int) * (633427302281 : Int) * (347576198203922841306398720000 : Int) = (964727611601524454257504846661 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) - (1 : Rat))) = N3.frac (964727611601524454257504846661) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (815905848587 : Int) * (34757619820392284130639872 : Int) = (21594709045921792398515625 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.lo) = N3.frac (21594709045921792398515625) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((964727611601524454257504846661 : Int) * 34757619820392284130639872 + (21594709045921792398515625 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (1180674702060742378242661096661 : Int) * 347576198203922841306398720000 * 34757619820392284130639872 := rfl
  have hBridge57 : ((q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.lo)) = N3.frac (1180674702060742378242661096661) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3465877860257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1266854604705 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) - (1 : Rat)) = N3.frac (1266854604705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (139030479281569136522559488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1523028148814389981 : Int) * (1266854604705 : Int) * (139030479281569136522559488000 : Int) = (385891044684168386759093492121 : Int) * 316118710728845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) - (1 : Rat))) = N3.frac (385891044684168386759093492121) (139030479281569136522559488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (203976462147 : Int) * (8689404955098071032659968 : Int) = (5398677261487064889140625 : Int) * 63223742145769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.hi) = N3.frac (5398677261487064889140625) (8689404955098071032659968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (139030479281569136522559488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (139030479281569136522559488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((385891044684168386759093492121 : Int) * 8689404955098071032659968 + (5398677261487064889140625 : Int) * 139030479281569136522559488000) * (139030479281569136522559488000 : Int) = (472269880867961424985343492121 : Int) * 139030479281569136522559488000 * 8689404955098071032659968 := rfl
  have hBridge77 : ((q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.hi)) = N3.frac (472269880867961424985343492121) (139030479281569136522559488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3734909266644 : Int) * 347576198203922841306398720000 ≤ (1180674702060742378242661096661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27624740931354495785092775936 rfl
  have hInt80 : (1180674702060742378242661096661 : Int) * 1099511627776 < ((3734909266644 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319951457272568345521305944063 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.lo))) = N3.frac (3734909266644) 1099511627776 := root129_rdn_cert (3734909266644 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (139030479281569136522559488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3734909266990 : Int)-1) * 139030479281569136522559488000 < (472269880867961424985343492121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55131085213214176221799120895 rfl
  have hInt84 : (472269880867961424985343492121 : Int) * 1099511627776 ≤ (3734909266990 : Int) * 139030479281569136522559488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83899394068354960300760367104 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.hi))) = N3.frac (3734909266990) 1099511627776 := root129_rup_cert (3734909266990 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082F02.g.lo = N3.frac (933727316661) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3734909266644 : Int) * 274877906944 = (933727316661 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.lo))) = q11EdgeS003G030082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082F02.g.hi = N3.frac (1867454633495) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3734909266990 : Int) * 549755813888 = (1867454633495 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F02AtanValue.hi))) = q11EdgeS003G030082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082F02.l.lo = N3.frac (1732938930057) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1732938930057 : Int) * 1099511627776 = (1732938930057 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.lo) = q11EdgeS003G030082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082F02.l.hi = N3.frac (3465877860257) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3465877860257 : Int) * 2199023255552 = (3465877860257 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F02LogValue.hi) = q11EdgeS003G030082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082F02.a.lo = N3.frac (815905848587) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815905848587 : Int) * 549755813888 = (815905848587 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G030082F02AtanValue.lo = q11EdgeS003G030082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082F02.a.hi = N3.frac (203976462147) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203976462147 : Int) * 137438953472 = (203976462147 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G030082F02AtanValue.hi = q11EdgeS003G030082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082F02_exact : edge (q11EdgeS003G030082X + frequencyEdge 2) q11EdgeS003G030082Y = q11EdgeS003G030082F02 := by
  rw [q11EdgeS003G030082F02U_exact]
  exact q11EdgeS003G030082F02AtU_exact

end Li2Lean.P0.Q11Data
end
