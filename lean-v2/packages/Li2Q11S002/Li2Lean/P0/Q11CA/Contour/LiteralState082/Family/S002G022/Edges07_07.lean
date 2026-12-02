/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P07U : Rat := ((795928728662985107683 : Rat) / 628878820057257600625)
def q11EdgeS002G022082P07LogArgument : Rat := ((646215616274991135970172249957439105628489 : Rat) / 395488570316608584637440957829332000390625)
def q11EdgeS002G022082P07AtanArgument : Rat := ((18509970434022909481 : Rat) / 2622145893750000000)
theorem q11EdgeS002G022082P07U_exact : q11EdgeS002G022082X - pinnedEdge 7 = q11EdgeS002G022082P07U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (36 : Int) * 5031030560458060805000) * (628878820057257600625 : Int) = (795928728662985107683 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 7) = N3.frac (795928728662985107683) (628878820057257600625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P07U = N3.frac (795928728662985107683) (628878820057257600625) := rfl
  have hInt9 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (795928728662985107683 : Int) * 628878820057257600625 = (795928728662985107683 : Int) * 628878820057257600625 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 7) = q11EdgeS002G022082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P07LogArgument_exact : q11EdgeS002G022082P07U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P07LogArgument := by
  have hBridge1 : q11EdgeS002G022082P07U = N3.frac (795928728662985107683) (628878820057257600625) := rfl
  have hInt2 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (795928728662985107683 : Int) * (795928728662985107683 : Int) * (395488570316608584637440957829332000390625 : Int) = (633502541111075771321695687457439105628489 : Int) * 628878820057257600625 * 628878820057257600625 := rfl
  have hBridge6 : (q11EdgeS002G022082P07U * q11EdgeS002G022082P07U) = N3.frac (633502541111075771321695687457439105628489) (395488570316608584637440957829332000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07U ^ 2) = (q11EdgeS002G022082P07U * q11EdgeS002G022082P07U) := pow_two q11EdgeS002G022082P07U
  have hBridge8 : (q11EdgeS002G022082P07U ^ 2) = N3.frac (633502541111075771321695687457439105628489) (395488570316608584637440957829332000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((633502541111075771321695687457439105628489 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 395488570316608584637440957829332000390625) * (395488570316608584637440957829332000390625 : Int) = (646215616274991135970172249957439105628489 : Int) * 395488570316608584637440957829332000390625 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P07U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P07LogArgument = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := rfl
  have hInt23 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646215616274991135970172249957439105628489 : Int) * 395488570316608584637440957829332000390625 = (646215616274991135970172249957439105628489 : Int) * 395488570316608584637440957829332000390625 := rfl
  have hBridge26 : ((q11EdgeS002G022082P07U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P07AtanArgument_exact : q11EdgeS002G022082P07U / q11EdgeS002G022082Y = q11EdgeS002G022082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P07U = N3.frac (795928728662985107683) (628878820057257600625) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2622145893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (795928728662985107683 : Int) * 1006206112091612161 * (2622145893750000000 : Int) = (18509970434022909481 : Int) * 628878820057257600625 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P07U / q11EdgeS002G022082Y) = N3.frac (18509970434022909481) (2622145893750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P07AtanArgument = N3.frac (18509970434022909481) (2622145893750000000) := rfl
  have hInt10 : (2622145893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2622145893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18509970434022909481 : Int) * 2622145893750000000 = (18509970434022909481 : Int) * 2622145893750000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P07U / q11EdgeS002G022082Y) = q11EdgeS002G022082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P07LogK : Int := 1
def q11EdgeS002G022082P07LogDown : Rat := ((898283335439 : Rat) / 1099511627776)
def q11EdgeS002G022082P07LogUp : Rat := ((56142708465 : Rat) / 68719476736)
def q11EdgeS002G022082P07LogY : Rat := ((-201228292337 : Rat) / 1997794963215)
theorem q11EdgeS002G022082P07LogK_exact : logRed q11EdgeS002G022082P07LogArgument = q11EdgeS002G022082P07LogK := by
  have hBridge1 : q11EdgeS002G022082P07LogArgument = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := rfl
  have hInt2 : (395488570316608584637440957829332000390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-54927621817069337938704182090634123189466 : Int) * 646215616274991135970172249957439105628489 + (89749969144801074651028073514894040927115 : Int) * 395488570316608584637440957829332000390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P07LogArgument.num = (646215616274991135970172249957439105628489 : Int) ∧ q11EdgeS002G022082P07LogArgument.den = (395488570316608584637440957829332000390625 : Nat) := N3.canonical hInt2 (-54927621817069337938704182090634123189466) (89749969144801074651028073514894040927115) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 646215616274991135970172249957439105628489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (646215616274991135970172249957439105628489 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 646215616274991135970172249957439105628489 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395488570316608584637440957829332000390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395488570316608584637440957829332000390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395488570316608584637440957829332000390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646215616274991135970172249957439105628489 : Int) * 1 * (395488570316608584637440957829332000390625 : Int) = (646215616274991135970172249957439105628489 : Int) * 395488570316608584637440957829332000390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P07LogArgument / pow2z (0 : Int)) = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395488570316608584637440957829332000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395488570316608584637440957829332000390624 rfl
  have hInt41 : (4 : Int) * 395488570316608584637440957829332000390625 < (646215616274991135970172249957439105628489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356692567558539069360752918554989315322966 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 646215616274991135970172249957439105628489 : Int) - (Nat.log2 395488570316608584637440957829332000390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G022082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G022082P07LogDown_exact : rdn (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK) = q11EdgeS002G022082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogArgument = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := rfl
  have hInt10 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790977140633217169274881915658664000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646215616274991135970172249957439105628489 : Int) * 1 * (790977140633217169274881915658664000781250 : Int) = (646215616274991135970172249957439105628489 : Int) * 395488570316608584637440957829332000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK) = N3.frac (646215616274991135970172249957439105628489) (790977140633217169274881915658664000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790977140633217169274881915658664000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898283335439 : Int) * 790977140633217169274881915658664000781250 ≤ (646215616274991135970172249957439105628489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 777206217052639293081636509600192097591714 rfl
  have hInt18 : (646215616274991135970172249957439105628489 : Int) * 1099511627776 < ((898283335439 : Int)+1) * 790977140633217169274881915658664000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13770923580577876193245406058471903189535 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK)) = N3.frac (898283335439) 1099511627776 := root129_rdn_cert (898283335439 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P07LogDown = N3.frac (898283335439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898283335439 : Int) * 1099511627776 = (898283335439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK)) = q11EdgeS002G022082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P07LogUp_exact : rup (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK) = q11EdgeS002G022082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogArgument = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := rfl
  have hInt10 : (395488570316608584637440957829332000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790977140633217169274881915658664000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646215616274991135970172249957439105628489 : Int) * 1 * (790977140633217169274881915658664000781250 : Int) = (646215616274991135970172249957439105628489 : Int) * 395488570316608584637440957829332000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK) = N3.frac (646215616274991135970172249957439105628489) (790977140633217169274881915658664000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790977140633217169274881915658664000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898283335440 : Int)-1) * 790977140633217169274881915658664000781250 < (646215616274991135970172249957439105628489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 777206217052639293081636509600192097591713 rfl
  have hInt18 : (646215616274991135970172249957439105628489 : Int) * 1099511627776 ≤ (898283335440 : Int) * 790977140633217169274881915658664000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13770923580577876193245406058471903189536 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK)) = N3.frac (898283335440) 1099511627776 := root129_rup_cert (898283335440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P07LogUp = N3.frac (56142708465) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898283335440 : Int) * 68719476736 = (56142708465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P07LogArgument / pow2z q11EdgeS002G022082P07LogK)) = q11EdgeS002G022082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P07LogY_exact : logCoordinate q11EdgeS002G022082P07LogDown = q11EdgeS002G022082P07LogY := by
  have hBridge1 : q11EdgeS002G022082P07LogDown = N3.frac (898283335439) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898283335439 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201228292337 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P07LogDown - (1 : Rat)) = N3.frac (-201228292337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898283335439 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997794963215 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P07LogDown + (1 : Rat)) = N3.frac (1997794963215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201228292337 : Int) * 1099511627776 * (1997794963215 : Int) = (-201228292337 : Int) * 1099511627776 * (1997794963215 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P07LogDown - (1 : Rat)) / (q11EdgeS002G022082P07LogDown + (1 : Rat))) = N3.frac (-201228292337) (1997794963215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P07LogDown = ((q11EdgeS002G022082P07LogDown - (1 : Rat)) / (q11EdgeS002G022082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P07LogDown = N3.frac (-201228292337) (1997794963215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt23 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201228292337 : Int) * 1997794963215 = (-201228292337 : Int) * 1997794963215 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P07LogDown = q11EdgeS002G022082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P07LogH0 : Rat := ((78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868 : Rat) / 77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125)
def q11EdgeS002G022082P07LogH1 : Rat := ((6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047 : Rat) / 19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125)
def q11EdgeS002G022082P07LogH2 : Rat := ((986249905512916848407959919656909098948901253857261141572365901386434571488 : Rat) / 4895490457413180698946877678134058481637714700604868149246543652216037078125)
def q11EdgeS002G022082P07LogH3 : Rat := ((176619287930591217929486041699671234745443581681527 : Rat) / 1226575768081246989413970469931747028142044858298125)
def q11EdgeS002G022082P07LogH4 : Rat := ((4918607477361249047865844 : Rat) / 43903031865519455234498475)
def q11EdgeS002G022082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P07LogP1 : Rat := ((40492825636865132921569 : Rat) / 3991184715047223203136225)
def q11EdgeS002G022082P07LogP2 : Rat := ((1639668928057562157586862016057750513505421761 : Rat) / 15929555429626584278103512596516195170675907250625)
def q11EdgeS002G022082P07LogP3 : Rat := ((66394828006020424188533107366214860764607421602388120515615478863009 : Rat) / 63577798148223125960349060754987772488801489618245040899305761717091390625)
def q11EdgeS002G022082P07LogP4 : Rat := ((2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121 : Rat) / 253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625)
def q11EdgeS002G022082P07LogP5 : Rat := ((108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849 : Rat) / 1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625)
def q11EdgeS002G022082P07LogP6 : Rat := ((4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081 : Rat) / 4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625)
theorem q11EdgeS002G022082P07LogH6_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 6 0 = q11EdgeS002G022082P07LogH6 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P07LogH5_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 5 1 = q11EdgeS002G022082P07LogH5 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40492825636865132921569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3991184715047223203136225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH6)) = q11EdgeS002G022082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 5 0 q11EdgeS002G022082P07LogH6 q11EdgeS002G022082P07LogH5 q11EdgeS002G022082P07LogH6_exact hBridge32
theorem q11EdgeS002G022082P07LogH4_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 4 2 = q11EdgeS002G022082P07LogH4 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH4 = N3.frac (4918607477361249047865844) (43903031865519455234498475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43903031865519455234498475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40492825636865132921569 : Int) * (1 : Int) * (43903031865519455234498475 : Int) = (40492825636865132921569 : Int) * 3991184715047223203136225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH5) = N3.frac (40492825636865132921569) (43903031865519455234498475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43903031865519455234498475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43903031865519455234498475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43903031865519455234498475 + (40492825636865132921569 : Int) * 9) * (43903031865519455234498475 : Int) = (4918607477361249047865844 : Int) * 9 * 43903031865519455234498475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH5)) = N3.frac (4918607477361249047865844) (43903031865519455234498475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43903031865519455234498475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43903031865519455234498475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4918607477361249047865844 : Int) * 43903031865519455234498475 = (4918607477361249047865844 : Int) * 43903031865519455234498475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH5)) = q11EdgeS002G022082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 4 1 q11EdgeS002G022082P07LogH5 q11EdgeS002G022082P07LogH4 q11EdgeS002G022082P07LogH5_exact hBridge32
theorem q11EdgeS002G022082P07LogH3_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 3 3 = q11EdgeS002G022082P07LogH3 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH3 = N3.frac (176619287930591217929486041699671234745443581681527) (1226575768081246989413970469931747028142044858298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P07LogH4 = N3.frac (4918607477361249047865844) (43903031865519455234498475) := rfl
  have hInt19 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43903031865519455234498475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175225109725892427059138638561678146877434979756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40492825636865132921569 : Int) * (4918607477361249047865844 : Int) * (175225109725892427059138638561678146877434979756875 : Int) = (199168314956970124335343305427583981144085989236 : Int) * 3991184715047223203136225 * 43903031865519455234498475 := rfl
  have hBridge23 : ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH4) = N3.frac (199168314956970124335343305427583981144085989236) (175225109725892427059138638561678146877434979756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175225109725892427059138638561678146877434979756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1226575768081246989413970469931747028142044858298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175225109725892427059138638561678146877434979756875 + (199168314956970124335343305427583981144085989236 : Int) * 7) * (1226575768081246989413970469931747028142044858298125 : Int) = (176619287930591217929486041699671234745443581681527 : Int) * 7 * 175225109725892427059138638561678146877434979756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH4)) = N3.frac (176619287930591217929486041699671234745443581681527) (1226575768081246989413970469931747028142044858298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1226575768081246989413970469931747028142044858298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226575768081246989413970469931747028142044858298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176619287930591217929486041699671234745443581681527 : Int) * 1226575768081246989413970469931747028142044858298125 = (176619287930591217929486041699671234745443581681527 : Int) * 1226575768081246989413970469931747028142044858298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH4)) = q11EdgeS002G022082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 3 2 q11EdgeS002G022082P07LogH4 q11EdgeS002G022082P07LogH3 q11EdgeS002G022082P07LogH4_exact hBridge32
theorem q11EdgeS002G022082P07LogH2_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 2 4 = q11EdgeS002G022082P07LogH2 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH2 = N3.frac (986249905512916848407959919656909098948901253857261141572365901386434571488) (4895490457413180698946877678134058481637714700604868149246543652216037078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P07LogH3 = N3.frac (176619287930591217929486041699671234745443581681527) (1226575768081246989413970469931747028142044858298125) := rfl
  have hInt19 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1226575768081246989413970469931747028142044858298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40492825636865132921569 : Int) * (176619287930591217929486041699671234745443581681527 : Int) * (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) = (7151814030280708618584384030097402621358313736287511723057170943227155863 : Int) * 3991184715047223203136225 * 1226575768081246989413970469931747028142044858298125 := rfl
  have hBridge23 : ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH3) = N3.frac (7151814030280708618584384030097402621358313736287511723057170943227155863) (4895490457413180698946877678134058481637714700604868149246543652216037078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4895490457413180698946877678134058481637714700604868149246543652216037078125 + (7151814030280708618584384030097402621358313736287511723057170943227155863 : Int) * 5) * (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) = (986249905512916848407959919656909098948901253857261141572365901386434571488 : Int) * 5 * 4895490457413180698946877678134058481637714700604868149246543652216037078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH3)) = N3.frac (986249905512916848407959919656909098948901253857261141572365901386434571488) (4895490457413180698946877678134058481637714700604868149246543652216037078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (986249905512916848407959919656909098948901253857261141572365901386434571488 : Int) * 4895490457413180698946877678134058481637714700604868149246543652216037078125 = (986249905512916848407959919656909098948901253857261141572365901386434571488 : Int) * 4895490457413180698946877678134058481637714700604868149246543652216037078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH3)) = q11EdgeS002G022082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 2 3 q11EdgeS002G022082P07LogH3 q11EdgeS002G022082P07LogH2 q11EdgeS002G022082P07LogH3_exact hBridge32
theorem q11EdgeS002G022082P07LogH1_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 1 5 = q11EdgeS002G022082P07LogH1 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH1 = N3.frac (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047) (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P07LogH2 = N3.frac (986249905512916848407959919656909098948901253857261141572365901386434571488) (4895490457413180698946877678134058481637714700604868149246543652216037078125) := rfl
  have hInt19 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4895490457413180698946877678134058481637714700604868149246543652216037078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40492825636865132921569 : Int) * (986249905512916848407959919656909098948901253857261141572365901386434571488 : Int) * (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) = (39936045458309254350503705173673931338127565627113770087000142982745942793687881354863678027624672 : Int) * 3991184715047223203136225 * 4895490457413180698946877678134058481637714700604868149246543652216037078125 := rfl
  have hBridge23 : ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH2) = N3.frac (39936045458309254350503705173673931338127565627113770087000142982745942793687881354863678027624672) (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 + (39936045458309254350503705173673931338127565627113770087000142982745942793687881354863678027624672 : Int) * 3) * (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) = (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047 : Int) * 3 * 19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH2)) = N3.frac (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047) (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047 : Int) * 19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 = (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047 : Int) * 19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH2)) = q11EdgeS002G022082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 1 4 q11EdgeS002G022082P07LogH2 q11EdgeS002G022082P07LogH1 q11EdgeS002G022082P07LogH2_exact hBridge32
theorem q11EdgeS002G022082P07LogH0_exact : hsum (q11EdgeS002G022082P07LogY ^ 2) 0 6 = q11EdgeS002G022082P07LogH0 := by
  have hBridge1 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt2 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge6 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge8 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P07LogH0 = N3.frac (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868) (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P07LogH1 = N3.frac (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047) (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125) := rfl
  have hInt19 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40492825636865132921569 : Int) * (6552871607553984582847726525349175519455889831354118004182663272247720961344964743752848139808484047 : Int) * (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) = (265344287425447623128794914822022535700411941689259993284960889385605893524782977888141750668062097901115929667714038709743 : Int) * 3991184715047223203136225 * 19538806686287025985491668460526504764353286797181012702286989387794925055653830587193953385342578125 := rfl
  have hBridge23 : ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH1) = N3.frac (265344287425447623128794914822022535700411941689259993284960889385605893524782977888141750668062097901115929667714038709743) (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 + (265344287425447623128794914822022535700411941689259993284960889385605893524782977888141750668062097901115929667714038709743 : Int) * 1) * (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) = (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868 : Int) * 1 * 77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH1)) = N3.frac (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868) (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868 : Int) * 77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 = (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868 : Int) * 77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P07LogY ^ 2) * q11EdgeS002G022082P07LogH1)) = q11EdgeS002G022082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 0 5 q11EdgeS002G022082P07LogH1 q11EdgeS002G022082P07LogH0 q11EdgeS002G022082P07LogH1_exact hBridge32
theorem q11EdgeS002G022082P07LogP0_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P07LogP0 := by
  have hBridge1 : q11EdgeS002G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P07LogP1_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P07LogP1 := by
  have hBridge1 : q11EdgeS002G022082P07LogP1 = N3.frac (40492825636865132921569) (3991184715047223203136225) := rfl
  have hBridge2 : q11EdgeS002G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt4 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge8 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge10 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40492825636865132921569 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1 * 3991184715047223203136225 := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogP0 * (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40492825636865132921569 : Int) * 3991184715047223203136225 = (40492825636865132921569 : Int) * 3991184715047223203136225 := rfl
  have hBridge19 : (q11EdgeS002G022082P07LogP0 * (q11EdgeS002G022082P07LogY ^ 2)) = q11EdgeS002G022082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 0 q11EdgeS002G022082P07LogP0 q11EdgeS002G022082P07LogP1 q11EdgeS002G022082P07LogP0_exact hBridge19
theorem q11EdgeS002G022082P07LogP2_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P07LogP2 := by
  have hBridge1 : q11EdgeS002G022082P07LogP2 = N3.frac (1639668928057562157586862016057750513505421761) (15929555429626584278103512596516195170675907250625) := rfl
  have hBridge2 : q11EdgeS002G022082P07LogP1 = N3.frac (40492825636865132921569) (3991184715047223203136225) := rfl
  have hBridge3 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt4 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge8 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge10 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge9.trans hBridge8
  have hInt11 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15929555429626584278103512596516195170675907250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40492825636865132921569 : Int) * (40492825636865132921569 : Int) * (15929555429626584278103512596516195170675907250625 : Int) = (1639668928057562157586862016057750513505421761 : Int) * 3991184715047223203136225 * 3991184715047223203136225 := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogP1 * (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (1639668928057562157586862016057750513505421761) (15929555429626584278103512596516195170675907250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15929555429626584278103512596516195170675907250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15929555429626584278103512596516195170675907250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1639668928057562157586862016057750513505421761 : Int) * 15929555429626584278103512596516195170675907250625 = (1639668928057562157586862016057750513505421761 : Int) * 15929555429626584278103512596516195170675907250625 := rfl
  have hBridge19 : (q11EdgeS002G022082P07LogP1 * (q11EdgeS002G022082P07LogY ^ 2)) = q11EdgeS002G022082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 1 q11EdgeS002G022082P07LogP1 q11EdgeS002G022082P07LogP2 q11EdgeS002G022082P07LogP1_exact hBridge19
theorem q11EdgeS002G022082P07LogP3_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P07LogP3 := by
  have hBridge1 : q11EdgeS002G022082P07LogP3 = N3.frac (66394828006020424188533107366214860764607421602388120515615478863009) (63577798148223125960349060754987772488801489618245040899305761717091390625) := rfl
  have hBridge2 : q11EdgeS002G022082P07LogP2 = N3.frac (1639668928057562157586862016057750513505421761) (15929555429626584278103512596516195170675907250625) := rfl
  have hBridge3 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt4 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge8 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge10 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge9.trans hBridge8
  have hInt11 : (15929555429626584278103512596516195170675907250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63577798148223125960349060754987772488801489618245040899305761717091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1639668928057562157586862016057750513505421761 : Int) * (40492825636865132921569 : Int) * (63577798148223125960349060754987772488801489618245040899305761717091390625 : Int) = (66394828006020424188533107366214860764607421602388120515615478863009 : Int) * 15929555429626584278103512596516195170675907250625 * 3991184715047223203136225 := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogP2 * (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (66394828006020424188533107366214860764607421602388120515615478863009) (63577798148223125960349060754987772488801489618245040899305761717091390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63577798148223125960349060754987772488801489618245040899305761717091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63577798148223125960349060754987772488801489618245040899305761717091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66394828006020424188533107366214860764607421602388120515615478863009 : Int) * 63577798148223125960349060754987772488801489618245040899305761717091390625 = (66394828006020424188533107366214860764607421602388120515615478863009 : Int) * 63577798148223125960349060754987772488801489618245040899305761717091390625 := rfl
  have hBridge19 : (q11EdgeS002G022082P07LogP2 * (q11EdgeS002G022082P07LogY ^ 2)) = q11EdgeS002G022082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 2 q11EdgeS002G022082P07LogP2 q11EdgeS002G022082P07LogP3 q11EdgeS002G022082P07LogP2_exact hBridge19
theorem q11EdgeS002G022082P07LogP4_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P07LogP4 := by
  have hBridge1 : q11EdgeS002G022082P07LogP4 = N3.frac (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121) (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625) := rfl
  have hBridge2 : q11EdgeS002G022082P07LogP3 = N3.frac (66394828006020424188533107366214860764607421602388120515615478863009) (63577798148223125960349060754987772488801489618245040899305761717091390625) := rfl
  have hBridge3 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt4 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge8 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge10 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge9.trans hBridge8
  have hInt11 : (63577798148223125960349060754987772488801489618245040899305761717091390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66394828006020424188533107366214860764607421602388120515615478863009 : Int) * (40492825636865132921569 : Int) * (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 : Int) = (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121 : Int) * 63577798148223125960349060754987772488801489618245040899305761717091390625 * 3991184715047223203136225 := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogP3 * (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121) (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121 : Int) * 253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 = (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121 : Int) * 253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 := rfl
  have hBridge19 : (q11EdgeS002G022082P07LogP3 * (q11EdgeS002G022082P07LogY ^ 2)) = q11EdgeS002G022082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 3 q11EdgeS002G022082P07LogP3 q11EdgeS002G022082P07LogP4 q11EdgeS002G022082P07LogP3_exact hBridge19
theorem q11EdgeS002G022082P07LogP5_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P07LogP5 := by
  have hBridge1 : q11EdgeS002G022082P07LogP5 = N3.frac (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849) (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625) := rfl
  have hBridge2 : q11EdgeS002G022082P07LogP4 = N3.frac (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121) (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625) := rfl
  have hBridge3 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt4 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge8 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge10 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge9.trans hBridge8
  have hInt11 : (253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2688514193637434946450947619492715877497481380235311253080786158991600253213677942492341121 : Int) * (40492825636865132921569 : Int) * (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 : Int) = (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849 : Int) * 253750736185545792019372317669175386550042685677675489640090771270063961761738059573947446562890625 * 3991184715047223203136225 := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogP4 * (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849) (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849 : Int) * 1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 = (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849 : Int) * 1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 := rfl
  have hBridge19 : (q11EdgeS002G022082P07LogP4 * (q11EdgeS002G022082P07LogY ^ 2)) = q11EdgeS002G022082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 4 q11EdgeS002G022082P07LogP4 q11EdgeS002G022082P07LogP5 q11EdgeS002G022082P07LogP4_exact hBridge19
theorem q11EdgeS002G022082P07LogP6_exact : (q11EdgeS002G022082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P07LogP6 := by
  have hBridge1 : q11EdgeS002G022082P07LogP6 = N3.frac (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081) (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625) := rfl
  have hBridge2 : q11EdgeS002G022082P07LogP5 = N3.frac (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849) (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625) := rfl
  have hBridge3 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hInt4 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge8 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge10 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge9.trans hBridge8
  have hInt11 : (1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108865536465197716027952497269438106181394568579838904792111095154924885523702650441594913657706029799417286538849 : Int) * (40492825636865132921569 : Int) * (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 : Int) = (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081 : Int) * 1012766059695730691601144446814539803860457899770427383418872764577480168262127578810821718146167729662628902159201650390625 * 3991184715047223203136225 := rfl
  have hBridge15 : (q11EdgeS002G022082P07LogP5 * (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081) (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081 : Int) * 4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 = (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081 : Int) * 4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 := rfl
  have hBridge19 : (q11EdgeS002G022082P07LogP5 * (q11EdgeS002G022082P07LogY ^ 2)) = q11EdgeS002G022082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07LogY ^ 2) 5 q11EdgeS002G022082P07LogP5 q11EdgeS002G022082P07LogP6 q11EdgeS002G022082P07LogP5_exact hBridge19
def q11EdgeS002G022082P07LogPositive : QI := ⟨((269936334425 : Rat) / 549755813888), ((134968167213 : Rat) / 274877906944)⟩
theorem q11EdgeS002G022082P07LogPositive_exact : logPos q11EdgeS002G022082P07LogArgument q11EdgeS002G022082P07LogK = q11EdgeS002G022082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P07LogArgument q11EdgeS002G022082P07LogK q11EdgeS002G022082P07LogDown q11EdgeS002G022082P07LogUp q11EdgeS002G022082P07LogY q11EdgeS002G022082P07LogH0 q11EdgeS002G022082P07LogP6 q11EdgeS002G022082P07LogPositive
    q11EdgeS002G022082P07LogDown_exact q11EdgeS002G022082P07LogUp_exact q11EdgeS002G022082P07LogY_exact q11EdgeS002G022082P07LogH0_exact q11EdgeS002G022082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P07LogDown = N3.frac (898283335439) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P07LogUp = N3.frac (56142708465) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G022082P07LogY = N3.frac (-201228292337) (1997794963215) := rfl
  have hBridge7 : q11EdgeS002G022082P07LogH0 = N3.frac (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868) (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125) := rfl
  have hBridge8 : q11EdgeS002G022082P07LogP6 = N3.frac (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081) (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898283335439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898283335438 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997794963215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997794963214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201228292337 : Int) * 1 < (0 : Int) * 1997794963215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201228292336 rfl
  have hBridge16 : q11EdgeS002G022082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082P07LogY) = N3.frac (201228292337) (1997794963215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201228292337) (1997794963215))
  have hInt18 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201228292337 : Int) * (78248330883996710876416917319541587432955670224012168516538163761851578849708606546321414047922977281923541395926241118787868 : Int) * (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) = (-15745778002007195771186090917469072998787848995799286923291249236687049157174169665368077437998663400146320053701766708740995044992967516 : Int) * 1997794963215 * 77982986596571263253288122404719564897255258282322908523253202872465972956183823568433272297254915184022425466258527080078125 := rfl
  have hBridge22 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0) = N3.frac (-15745778002007195771186090917469072998787848995799286923291249236687049157174169665368077437998663400146320053701766708740995044992967516) (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15745778002007195771186090917469072998787848995799286923291249236687049157174169665368077437998663400146320053701766708740995044992967516 : Int) * (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) = (-31491556004014391542372181834938145997575697991598573846582498473374098314348339330736154875997326800292640107403533417481990089985935032 : Int) * 1 * 155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) = N3.frac (-31491556004014391542372181834938145997575697991598573846582498473374098314348339330736154875997326800292640107403533417481990089985935032) (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8075359775262105246001549237592779916756860934350385653441833907539864980911128537633401254626606303809370464513435164042245339652765494794758699913382568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201228292337 : Int) * (4408273185949034057005635979180611907329122536596589238102383767383546102523152296334424989060931008066325755812780149290080851388534081 : Int) * (8075359775262105246001549237592779916756860934350385653441833907539864980911128537633401254626606303809370464513435164042245339652765494794758699913382568359375 : Int) = (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * 1997794963215 * 4042136417376203944441352257798183857634569181241325053573552843631607013682481203498593361842613040472066031939405268775459019347843758496337890625 := rfl
  have hBridge32 : ((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) = N3.frac (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297) (8075359775262105246001549237592779916756860934350385653441833907539864980911128537633401254626606303809370464513435164042245339652765494794758699913382568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997794963215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201228292337 : Int) * (-201228292337 : Int) * (3991184715047223203136225 : Int) = (40492825636865132921569 : Int) * 1997794963215 * 1997794963215 := rfl
  have hBridge37 : (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) = N3.frac (40492825636865132921569) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082P07LogY ^ 2) = (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogY) := pow_two q11EdgeS002G022082P07LogY
  have hBridge39 : (q11EdgeS002G022082P07LogY ^ 2) = N3.frac (40492825636865132921569) (3991184715047223203136225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3991184715047223203136225 - (40492825636865132921569 : Int) * 1) * (3991184715047223203136225 : Int) = (3950691889410358070214656 : Int) * 1 * 3991184715047223203136225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2)) = N3.frac (3950691889410358070214656) (3991184715047223203136225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8075359775262105246001549237592779916756860934350385653441833907539864980911128537633401254626606303809370464513435164042245339652765494794758699913382568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3991184715047223203136225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7993430684357883871367131041318395678627194640198234658259563180267211769864194309649904876436566824011708414752641898746261585680796297676582184550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3950691889410358070214656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * 3991184715047223203136225 * (7993430684357883871367131041318395678627194640198234658259563180267211769864194309649904876436566824011708414752641898746261585680796297676582184550400000000000 : Int) = (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * 8075359775262105246001549237592779916756860934350385653441833907539864980911128537633401254626606303809370464513435164042245339652765494794758699913382568359375 * (3950691889410358070214656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))) = N3.frac (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297) (7993430684357883871367131041318395678627194640198234658259563180267211769864194309649904876436566824011708414752641898746261585680796297676582184550400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7993430684357883871367131041318395678627194640198234658259563180267211769864194309649904876436566824011708414752641898746261585680796297676582184550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * (3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 : Int) = (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * 1 * 7993430684357883871367131041318395678627194640198234658259563180267211769864194309649904876436566824011708414752641898746261585680796297676582184550400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2)))) = N3.frac (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297) (3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G022082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G022082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G022082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56142708465 : Int) * 1099511627776 - (898283335439 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082P07LogUp - q11EdgeS002G022082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898283335439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898283335439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898283335439 : Int) = (1 : Int) * 1099511627776 * (898283335439 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082P07LogUp - q11EdgeS002G022082P07LogDown) / q11EdgeS002G022082P07LogDown) = N3.frac (1) (898283335439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8792773752793672258503844145450235246489914104218058124085519498293932946850613740614895364080223506412879256227906088620887744248875927444240403005440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31491556004014391542372181834938145997575697991598573846582498473374098314348339330736154875997326800292640107403533417481990089985935032 : Int) * 3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 - (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * 155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875) * (8792773752793672258503844145450235246489914104218058124085519498293932946850613740614895364080223506412879256227906088620887744248875927444240403005440000000000 : Int) = (-1777334784144404727507572409084543766894625968604171057976324970349026434220139601438815280198217154314221476753030625345248604970014809868701015986425969691039 : Int) * 155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 * 3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) = N3.frac (-1777334784144404727507572409084543766894625968604171057976324970349026434220139601438815280198217154314221476753030625345248604970014809868701015986425969691039) (8792773752793672258503844145450235246489914104218058124085519498293932946850613740614895364080223506412879256227906088620887744248875927444240403005440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8792773752793672258503844145450235246489914104218058124085519498293932946850613740614895364080223506412879256227906088620887744248875927444240403005440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (429334655898128528247258014914562267895015337120022369340113256752633444670440124053461687699229663399066369933003226983441784387152144894738300928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1777334784144404727507572409084543766894625968604171057976324970349026434220139601438815280198217154314221476753030625345248604970014809868701015986425969691039 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8792773752793672258503844145450235246489914104218058124085519498293932946850613740614895364080223506412879256227906088620887744248875927444240403005440000000000) * (429334655898128528247258014914562267895015337120022369340113256752633444670440124053461687699229663399066369933003226983441784387152144894738300928000000000000000000000 : Int) = (210808181245411071287125354513741252151100528273829895120399213371991445050773246175574630570020626338113150111851380672341089995873826570889590822561832297049554567101 : Int) * 8792773752793672258503844145450235246489914104218058124085519498293932946850613740614895364080223506412879256227906088620887744248875927444240403005440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogK : Rat) * L2.lo)) = N3.frac (210808181245411071287125354513741252151100528273829895120399213371991445050773246175574630570020626338113150111851380672341089995873826570889590822561832297049554567101) (429334655898128528247258014914562267895015337120022369340113256752633444670440124053461687699229663399066369933003226983441784387152144894738300928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14654622921322787097506406909083725410816523507030096873475865830489888244751022901024825606800372510688132093713176814368146240414793212407067338342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31491556004014391542372181834938145997575697991598573846582498473374098314348339330736154875997326800292640107403533417481990089985935032 : Int) * 3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 + (887069285363510586005899239675161418610567822667953440241974579879619620722245863597556525215551051996558704276166600922054892577577788421355637297 : Int) * 155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875) * (14654622921322787097506406909083725410816523507030096873475865830489888244751022901024825606800372510688132093713176814368146240414793212407067338342400000000000 : Int) = (-2962224640234169371086621604176863017066758763937140932594309958686602910114448791846062330663979842672121753540409611744055786543262947235599456195620008144887 : Int) * 155794017839092924916228825727333140496302873974598619117964442404729090778338446612676199264276461825542026440099033331624759093701171875 * 3996715342178941935683565520659197839313597320099117329129781590133605884932097154824952438218283412005854207376320949373130792840398148838291092275200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) = N3.frac (-2962224640234169371086621604176863017066758763937140932594309958686602910114448791846062330663979842672121753540409611744055786543262947235599456195620008144887) (14654622921322787097506406909083725410816523507030096873475865830489888244751022901024825606800372510688132093713176814368146240414793212407067338342400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14654622921322787097506406909083725410816523507030096873475865830489888244751022901024825606800372510688132093713176814368146240414793212407067338342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898283335439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2093517560188969585358058129869103630116646215290013839067980832927126892107288985860689372400053215812590299101882402052592320059256173201009619763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2962224640234169371086621604176863017066758763937140932594309958686602910114448791846062330663979842672121753540409611744055786543262947235599456195620008144887 : Int) * 898283335439 + (1 : Int) * 14654622921322787097506406909083725410816523507030096873475865830489888244751022901024825606800372510688132093713176814368146240414793212407067338342400000000000) * (2093517560188969585358058129869103630116646215290013839067980832927126892107288985860689372400053215812590299101882402052592320059256173201009619763200000000000 : Int) = (-423174948602550762751802756461701958837907672556428023330156961246621709371014971863696096540626414514402732871096833813441290340233498322229320490574286877841 : Int) * 14654622921322787097506406909083725410816523507030096873475865830489888244751022901024825606800372510688132093713176814368146240414793212407067338342400000000000 * 898283335439 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogUp - q11EdgeS002G022082P07LogDown) / q11EdgeS002G022082P07LogDown)) = N3.frac (-423174948602550762751802756461701958837907672556428023330156961246621709371014971863696096540626414514402732871096833813441290340233498322229320490574286877841) (2093517560188969585358058129869103630116646215290013839067980832927126892107288985860689372400053215812590299101882402052592320059256173201009619763200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2093517560188969585358058129869103630116646215290013839067980832927126892107288985860689372400053215812590299101882402052592320059256173201009619763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20444507423720406107012286424502965137857873196191541397148250321553973555735244002545794652344269685669827139666820332544846875578673566416109568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-423174948602550762751802756461701958837907672556428023330156961246621709371014971863696096540626414514402732871096833813441290340233498322229320490574286877841 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2093517560188969585358058129869103630116646215290013839067980832927126892107288985860689372400053215812590299101882402052592320059256173201009619763200000000000) * (20444507423720406107012286424502965137857873196191541397148250321553973555735244002545794652344269685669827139666820332544846875578673566416109568000000000000000000000 : Int) = (10038484821241885844305991597236816536664007642905180076501886944465722906495996839623684062845189858860914732954846593668046846895363632756179263663339765102134295799 : Int) * 2093517560188969585358058129869103630116646215290013839067980832927126892107288985860689372400053215812590299101882402052592320059256173201009619763200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogUp - q11EdgeS002G022082P07LogDown) / q11EdgeS002G022082P07LogDown)) + ((q11EdgeS002G022082P07LogK : Rat) * L2.hi)) = N3.frac (10038484821241885844305991597236816536664007642905180076501886944465722906495996839623684062845189858860914732954846593668046846895363632756179263663339765102134295799) (20444507423720406107012286424502965137857873196191541397148250321553973555735244002545794652344269685669827139666820332544846875578673566416109568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (429334655898128528247258014914562267895015337120022369340113256752633444670440124053461687699229663399066369933003226983441784387152144894738300928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539872668850 : Int) * 429334655898128528247258014914562267895015337120022369340113256752633444670440124053461687699229663399066369933003226983441784387152144894738300928000000000000000000000 ≤ (210808181245411071287125354513741252151100528273829895120399213371991445050773246175574630570020626338113150111851380672341089995873826570889590822561832297049554567101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120919655989376806686876814346401689503270138214141313278757514522832393110187330804895142572724093940900184825726266355250061148465417375759322538084904208955527397376 rfl
  have hInt115 : (210808181245411071287125354513741252151100528273829895120399213371991445050773246175574630570020626338113150111851380672341089995873826570889590822561832297049554567101 : Int) * 1099511627776 < ((539872668850 : Int)+1) * 429334655898128528247258014914562267895015337120022369340113256752633444670440124053461687699229663399066369933003226983441784387152144894738300928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308414999908751721560381200568160578391745198905881056061355742229801051560252793248566545126505569458166185107276960628191723238686727518978978389915095791044472602623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogK : Rat) * L2.lo))) = N3.frac (539872668850) 1099511627776 := root129_rdn_cert (539872668850 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20444507423720406107012286424502965137857873196191541397148250321553973555735244002545794652344269685669827139666820332544846875578673566416109568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539872668852 : Int)-1) * 20444507423720406107012286424502965137857873196191541397148250321553973555735244002545794652344269685669827139666820332544846875578673566416109568000000000000000000000 < (10038484821241885844305991597236816536664007642905180076501886944465722906495996839623684062845189858860914732954846593668046846895363632756179263663339765102134295799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20316337882570744263578223845376688691714500467118700642667274379318952346298881913159204748867607719765908648225227862758286479587859836339127615997158465713968513023 rfl
  have hInt119 : (10038484821241885844305991597236816536664007642905180076501886944465722906495996839623684062845189858860914732954846593668046846895363632756179263663339765102134295799 : Int) * 1099511627776 ≤ (539872668852 : Int) * 20444507423720406107012286424502965137857873196191541397148250321553973555735244002545794652344269685669827139666820332544846875578673566416109568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128169541149661843434062579126276446143372729072840754480975942235021209436362089386589903476661965903918491441592469786560395990813730076981952002841534286031486976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogUp - q11EdgeS002G022082P07LogDown) / q11EdgeS002G022082P07LogDown)) + ((q11EdgeS002G022082P07LogK : Rat) * L2.hi))) = N3.frac (539872668852) 1099511627776 := root129_rup_cert (539872668852 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082P07LogPositive.lo = N3.frac (269936334425) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G022082P07LogPositive.hi = N3.frac (134968167213) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539872668850 : Int) * 549755813888 = (269936334425 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogK : Rat) * L2.lo))) = q11EdgeS002G022082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539872668852 : Int) * 274877906944 = (134968167213 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082P07LogY * q11EdgeS002G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P07LogY) * q11EdgeS002G022082P07LogP6) / ((1 : Rat) - (q11EdgeS002G022082P07LogY ^ 2))))) + ((q11EdgeS002G022082P07LogUp - q11EdgeS002G022082P07LogDown) / q11EdgeS002G022082P07LogDown)) + ((q11EdgeS002G022082P07LogK : Rat) * L2.hi))) = q11EdgeS002G022082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082P07LogValue : QI := ⟨((269936334425 : Rat) / 549755813888), ((134968167213 : Rat) / 274877906944)⟩
theorem q11EdgeS002G022082P07LogValue_exact : logI q11EdgeS002G022082P07LogArgument = q11EdgeS002G022082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P07LogArgument q11EdgeS002G022082P07LogK q11EdgeS002G022082P07LogPositive q11EdgeS002G022082P07LogValue q11EdgeS002G022082P07LogK_exact q11EdgeS002G022082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P07LogArgument = N3.frac (646215616274991135970172249957439105628489) (395488570316608584637440957829332000390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395488570316608584637440957829332000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395488570316608584637440957829332000390624 rfl
  have hInt7 : (0 : Int) * 395488570316608584637440957829332000390625 < (646215616274991135970172249957439105628489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646215616274991135970172249957439105628488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P07LogPositive.lo = N3.frac (269936334425) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082P07LogPositive.hi = N3.frac (134968167213) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G022082P07LogValue.lo = N3.frac (269936334425) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082P07LogValue.hi = N3.frac (134968167213) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269936334425 : Int) * 549755813888 = (269936334425 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082P07LogPositive.lo = q11EdgeS002G022082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134968167213 : Int) * 274877906944 = (134968167213 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G022082P07LogPositive.hi = q11EdgeS002G022082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P07AtanMagnitude : Rat := ((18509970434022909481 : Rat) / 2622145893750000000)
def q11EdgeS002G022082P07AtanReduced : Rat := ((2622145893750000000 : Rat) / 18509970434022909481)
def q11EdgeS002G022082P07AtanRatio : Rat := ((-8021386859022909481 : Rat) / 76662027629841637924)
def q11EdgeS002G022082P07AtanDown : Rat := ((-7190333007 : Rat) / 68719476736)
def q11EdgeS002G022082P07AtanUp : Rat := ((-115045328111 : Rat) / 1099511627776)
def q11EdgeS002G022082P07AtanIndex : Nat := 1
theorem q11EdgeS002G022082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P07AtanArgument = q11EdgeS002G022082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P07AtanArgument = N3.frac (18509970434022909481) (2622145893750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2622145893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622145893749999999 rfl
  have hInt5 : (0 : Int) * 2622145893750000000 ≤ (18509970434022909481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18509970434022909481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P07AtanMagnitude = N3.frac (18509970434022909481) (2622145893750000000) := rfl
  have hInt8 : (2622145893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2622145893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18509970434022909481 : Int) * 2622145893750000000 = (18509970434022909481 : Int) * 2622145893750000000 := rfl
  have hBridge11 : q11EdgeS002G022082P07AtanArgument = q11EdgeS002G022082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P07AtanMagnitude = q11EdgeS002G022082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P07AtanMagnitude = N3.frac (18509970434022909481) (2622145893750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2622145893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622145893749999999 rfl
  have hInt5 : (1 : Int) * 2622145893750000000 < (18509970434022909481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15887824540272909480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2622145893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2622145893750000000 * (18509970434022909481 : Int) = (2622145893750000000 : Int) * 1 * (18509970434022909481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P07AtanMagnitude) = N3.frac (2622145893750000000) (18509970434022909481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P07AtanReduced = N3.frac (2622145893750000000) (18509970434022909481) := rfl
  have hInt14 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2622145893750000000 : Int) * 18509970434022909481 = (2622145893750000000 : Int) * 18509970434022909481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P07AtanMagnitude) = q11EdgeS002G022082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P07AtanIndex_exact : atIdx q11EdgeS002G022082P07AtanReduced = q11EdgeS002G022082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P07AtanReduced = N3.frac (2622145893750000000) (18509970434022909481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (18509970434022909481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18509970434022909480 rfl
  have hInt12 : (1 : Int) * 18509970434022909481 ≤ (2622145893750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2467196715977090519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G022082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (18509970434022909481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18509970434022909480 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2622145893750000000 : Int) * 8 < (3 : Int) * 18509970434022909481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34552744152068728442 rfl
  have hBridge25 : q11EdgeS002G022082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G022082P07AtanIndex]
theorem q11EdgeS002G022082P07AtanRatio_exact : (q11EdgeS002G022082P07AtanReduced - (q11EdgeS002G022082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P07AtanReduced * ((q11EdgeS002G022082P07AtanIndex : Rat) / 4)) = q11EdgeS002G022082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P07AtanReduced = N3.frac (2622145893750000000) (18509970434022909481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G022082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G022082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G022082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74039881736091637924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2622145893750000000 : Int) * 4 - (1 : Int) * 18509970434022909481) * (74039881736091637924 : Int) = (-8021386859022909481 : Int) * 18509970434022909481 * 4 := rfl
  have hBridge16 : (q11EdgeS002G022082P07AtanReduced - ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8021386859022909481) (74039881736091637924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2622145893750000000 : Int) * (1 : Int) * (18509970434022909481 : Int) = (655536473437500000 : Int) * 18509970434022909481 * 4 := rfl
  have hBridge22 : (q11EdgeS002G022082P07AtanReduced * ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (655536473437500000) (18509970434022909481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 18509970434022909481 + (655536473437500000 : Int) * 1) * (18509970434022909481 : Int) = (19165506907460409481 : Int) * 1 * 18509970434022909481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P07AtanReduced * ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19165506907460409481) (18509970434022909481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (74039881736091637924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18509970434022909481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76662027629841637924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19165506907460409481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8021386859022909481 : Int) * 18509970434022909481 * (76662027629841637924 : Int) = (-8021386859022909481 : Int) * 74039881736091637924 * (19165506907460409481 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P07AtanReduced - ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P07AtanReduced * ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8021386859022909481) (76662027629841637924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P07AtanRatio = N3.frac (-8021386859022909481) (76662027629841637924) := rfl
  have hInt35 : (76662027629841637924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76662027629841637924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8021386859022909481 : Int) * 76662027629841637924 = (-8021386859022909481 : Int) * 76662027629841637924 := rfl
  have hBridge38 : ((q11EdgeS002G022082P07AtanReduced - ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P07AtanReduced * ((q11EdgeS002G022082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P07AtanDown_exact : rdn q11EdgeS002G022082P07AtanRatio = q11EdgeS002G022082P07AtanDown := by
  have hBridge1 : q11EdgeS002G022082P07AtanRatio = N3.frac (-8021386859022909481) (76662027629841637924) := rfl
  have hInt2 : 0 < (76662027629841637924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115045328112 : Int) * 76662027629841637924 ≤ (-8021386859022909481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21045881236269175232 rfl
  have hInt4 : (-8021386859022909481 : Int) * 1099511627776 < ((-115045328112 : Int)+1) * 76662027629841637924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55616146393572462691 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P07AtanRatio) = N3.frac (-115045328112) 1099511627776 := root129_rdn_cert (-115045328112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115045328112 : Int) * 68719476736 = (-7190333007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P07AtanRatio) = q11EdgeS002G022082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P07AtanUp_exact : rup q11EdgeS002G022082P07AtanRatio = q11EdgeS002G022082P07AtanUp := by
  have hBridge1 : q11EdgeS002G022082P07AtanRatio = N3.frac (-8021386859022909481) (76662027629841637924) := rfl
  have hInt2 : 0 < (76662027629841637924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115045328111 : Int)-1) * 76662027629841637924 < (-8021386859022909481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21045881236269175231 rfl
  have hInt4 : (-8021386859022909481 : Int) * 1099511627776 ≤ (-115045328111 : Int) * 76662027629841637924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55616146393572462692 rfl
  have hBridge5 : (rup q11EdgeS002G022082P07AtanRatio) = N3.frac (-115045328111) 1099511627776 := root129_rup_cert (-115045328111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P07AtanUp = N3.frac (-115045328111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115045328111 : Int) * 1099511627776 = (-115045328111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P07AtanRatio) = q11EdgeS002G022082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P07AtanH0 : Rat := ((81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087 : Rat) / (35 * 2 ^ 360))
def q11EdgeS002G022082P07AtanH1 : Rat := ((17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331 : Rat) / (105 * 2 ^ 288))
def q11EdgeS002G022082P07AtanH2 : Rat := ((731469848901034544273494633370538791893825866822006486381913990807 : Rat) / (35 * 2 ^ 216))
def q11EdgeS002G022082P07AtanH3 : Rat := ((22112551319319381924453294409270424758244661 : Rat) / (7 * 2 ^ 144))
def q11EdgeS002G022082P07AtanH4 : Rat := ((4680065755709283126565 : Rat) / (9 * 2 ^ 72))
def q11EdgeS002G022082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P07AtanP1 : Rat := ((51700888751553662049 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G022082P07AtanP2 : Rat := ((2672981897700527980003305963262502878401 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G022082P07AtanP3 : Rat := ((138195539727931788442534456928640015732421217835674895503649 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G022082P07AtanP4 : Rat := ((7144832225434715827272369130673146745285012245087969338635682171494810192316801 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G022082P07AtanP5 : Rat := ((369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G022082P07AtanP6 : Rat := ((19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G022082P07AtanH6_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 6 0 = q11EdgeS002G022082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P07AtanH5_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 5 1 = q11EdgeS002G022082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51700888751553662049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH6)) = q11EdgeS002G022082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P07AtanDown ^ 2) 5 0 q11EdgeS002G022082P07AtanH6 q11EdgeS002G022082P07AtanH5 q11EdgeS002G022082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8fcdc367b361626 : q11EdgeS002G022082P07AtanH4 = N3.frac (4680065755709283126565) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanH4_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 4 2 = q11EdgeS002G022082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH4 = N3.frac (4680065755709283126565) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a8fcdc367b361626
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-51700888751553662049 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-4700080795595787459 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH5) = N3.frac (-4700080795595787459) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-4700080795595787459 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4680065755709283126565 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH5)) = N3.frac (4680065755709283126565) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4680065755709283126565 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4680065755709283126565 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH5)) = q11EdgeS002G022082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P07AtanDown ^ 2) 4 1 q11EdgeS002G022082P07AtanH5 q11EdgeS002G022082P07AtanH4 q11EdgeS002G022082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7df6031a2ba7575 : q11EdgeS002G022082P07AtanH3 = N3.frac (22112551319319381924453294409270424758244661) (((7 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanH3_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 3 3 = q11EdgeS002G022082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH3 = N3.frac (22112551319319381924453294409270424758244661) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e7df6031a2ba7575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P07AtanH4 = N3.frac (4680065755709283126565) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a8fcdc367b361626
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-51700888751553662049 : Int) * (4680065755709283126565 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (-26884839887320173868917694768276678247965 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH4) = N3.frac (-26884839887320173868917694768276678247965) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 144 : Nat) : Int) + (-26884839887320173868917694768276678247965 : Int) * 7) * (((7 * 2 ^ 144 : Nat) : Int) : Int) = (22112551319319381924453294409270424758244661 : Int) * 7 * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH4)) = N3.frac (22112551319319381924453294409270424758244661) (((7 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (22112551319319381924453294409270424758244661 : Int) * ((7 * 2 ^ 144 : Nat) : Int) = (22112551319319381924453294409270424758244661 : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH4)) = q11EdgeS002G022082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P07AtanDown ^ 2) 3 2 q11EdgeS002G022082P07AtanH4 q11EdgeS002G022082P07AtanH3 q11EdgeS002G022082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc1c52c8e8ccdb7b : q11EdgeS002G022082P07AtanH2 = N3.frac (731469848901034544273494633370538791893825866822006486381913990807) (((35 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanH2_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 2 4 = q11EdgeS002G022082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH2 = N3.frac (731469848901034544273494633370538791893825866822006486381913990807) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bc1c52c8e8ccdb7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P07AtanH3 = N3.frac (22112551319319381924453294409270424758244661) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e7df6031a2ba7575
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-51700888751553662049 : Int) * (22112551319319381924453294409270424758244661 : Int) * (((7 * 2 ^ 216 : Nat) : Int) : Int) = (-1143238555773152522386312083030846867687960196367458479652570389 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH3) = N3.frac (-1143238555773152522386312083030846867687960196367458479652570389) (((7 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 216 : Nat) : Int) + (-1143238555773152522386312083030846867687960196367458479652570389 : Int) * 5) * (((35 * 2 ^ 216 : Nat) : Int) : Int) = (731469848901034544273494633370538791893825866822006486381913990807 : Int) * 5 * ((7 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH3)) = N3.frac (731469848901034544273494633370538791893825866822006486381913990807) (((35 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (731469848901034544273494633370538791893825866822006486381913990807 : Int) * ((35 * 2 ^ 216 : Nat) : Int) = (731469848901034544273494633370538791893825866822006486381913990807 : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH3)) = q11EdgeS002G022082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P07AtanDown ^ 2) 2 3 q11EdgeS002G022082P07AtanH3 q11EdgeS002G022082P07AtanH2 q11EdgeS002G022082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f1354296473940e : q11EdgeS002G022082P07AtanH1 = N3.frac (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331) (((105 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanH1_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 1 5 = q11EdgeS002G022082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH1 = N3.frac (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8f1354296473940e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P07AtanH2 = N3.frac (731469848901034544273494633370538791893825866822006486381913990807) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bc1c52c8e8ccdb7b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-51700888751553662049 : Int) * (731469848901034544273494633370538791893825866822006486381913990807 : Int) * (((35 * 2 ^ 288 : Nat) : Int) : Int) = (-37817641283148153677616197341888002495735068028084619490905604966704644808748970783543 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH2) = N3.frac (-37817641283148153677616197341888002495735068028084619490905604966704644808748970783543) (((35 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 288 : Nat) : Int) + (-37817641283148153677616197341888002495735068028084619490905604966704644808748970783543 : Int) * 3) * (((105 * 2 ^ 288 : Nat) : Int) : Int) = (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331 : Int) * 3 * ((35 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH2)) = N3.frac (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331) (((105 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331 : Int) * ((105 * 2 ^ 288 : Nat) : Int) = (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331 : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH2)) = q11EdgeS002G022082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P07AtanDown ^ 2) 1 4 q11EdgeS002G022082P07AtanH2 q11EdgeS002G022082P07AtanH1 q11EdgeS002G022082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8999b4b26f636981 : q11EdgeS002G022082P07AtanH0 = N3.frac (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087) (((35 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanH0_exact : hsum (-q11EdgeS002G022082P07AtanDown ^ 2) 0 6 = q11EdgeS002G022082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge8 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (-51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P07AtanH0 = N3.frac (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8999b4b26f636981
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P07AtanH1 = N3.frac (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8f1354296473940e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-51700888751553662049 : Int) * (17292860350493088014405530093113065396028760073822916251943522376360468461012421231306331 : Int) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (-298018749725665470640652219337871457537651607449675140060508041663499394336073485679881023728786249056044073 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH1) = N3.frac (-298018749725665470640652219337871457537651607449675140060508041663499394336073485679881023728786249056044073) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 360 : Nat) : Int) + (-298018749725665470640652219337871457537651607449675140060508041663499394336073485679881023728786249056044073 : Int) * 1) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087 : Int) * 1 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH1)) = N3.frac (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087 : Int) * ((35 * 2 ^ 360 : Nat) : Int) = (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087 : Int) * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P07AtanDown ^ 2)) * q11EdgeS002G022082P07AtanH1)) = q11EdgeS002G022082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P07AtanDown ^ 2) 0 5 q11EdgeS002G022082P07AtanH1 q11EdgeS002G022082P07AtanH0 q11EdgeS002G022082P07AtanH1_exact hBridge33
theorem q11EdgeS002G022082P07AtanP0_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_452f6f166f59de9c : q11EdgeS002G022082P07AtanP1 = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanP1_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP1 = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_452f6f166f59de9c
  have hBridge2 : q11EdgeS002G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge10 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51700888751553662049 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07AtanP0 * (q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51700888751553662049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (51700888751553662049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P07AtanP0 * (q11EdgeS002G022082P07AtanDown ^ 2)) = q11EdgeS002G022082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07AtanDown ^ 2) 0 q11EdgeS002G022082P07AtanP0 q11EdgeS002G022082P07AtanP1 q11EdgeS002G022082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd706c3dbe5016f6 : q11EdgeS002G022082P07AtanP2 = N3.frac (2672981897700527980003305963262502878401) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanP2_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP2 = N3.frac (2672981897700527980003305963262502878401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fd706c3dbe5016f6
  have hBridge2 : q11EdgeS002G022082P07AtanP1 = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_452f6f166f59de9c
  have hBridge3 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge10 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51700888751553662049 : Int) * (51700888751553662049 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2672981897700527980003305963262502878401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07AtanP1 * (q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (2672981897700527980003305963262502878401) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2672981897700527980003305963262502878401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2672981897700527980003305963262502878401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P07AtanP1 * (q11EdgeS002G022082P07AtanDown ^ 2)) = q11EdgeS002G022082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07AtanDown ^ 2) 1 q11EdgeS002G022082P07AtanP1 q11EdgeS002G022082P07AtanP2 q11EdgeS002G022082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_862e43a4099c81a5 : q11EdgeS002G022082P07AtanP3 = N3.frac (138195539727931788442534456928640015732421217835674895503649) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanP3_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP3 = N3.frac (138195539727931788442534456928640015732421217835674895503649) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_862e43a4099c81a5
  have hBridge2 : q11EdgeS002G022082P07AtanP2 = N3.frac (2672981897700527980003305963262502878401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fd706c3dbe5016f6
  have hBridge3 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge10 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2672981897700527980003305963262502878401 : Int) * (51700888751553662049 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (138195539727931788442534456928640015732421217835674895503649 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07AtanP2 * (q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (138195539727931788442534456928640015732421217835674895503649) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138195539727931788442534456928640015732421217835674895503649 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (138195539727931788442534456928640015732421217835674895503649 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P07AtanP2 * (q11EdgeS002G022082P07AtanDown ^ 2)) = q11EdgeS002G022082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07AtanDown ^ 2) 2 q11EdgeS002G022082P07AtanP2 q11EdgeS002G022082P07AtanP3 q11EdgeS002G022082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_632c14e42d502429 : q11EdgeS002G022082P07AtanP4 = N3.frac (7144832225434715827272369130673146745285012245087969338635682171494810192316801) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanP4_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP4 = N3.frac (7144832225434715827272369130673146745285012245087969338635682171494810192316801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_632c14e42d502429
  have hBridge2 : q11EdgeS002G022082P07AtanP3 = N3.frac (138195539727931788442534456928640015732421217835674895503649) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_862e43a4099c81a5
  have hBridge3 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge10 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138195539727931788442534456928640015732421217835674895503649 : Int) * (51700888751553662049 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (7144832225434715827272369130673146745285012245087969338635682171494810192316801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07AtanP3 * (q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (7144832225434715827272369130673146745285012245087969338635682171494810192316801) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7144832225434715827272369130673146745285012245087969338635682171494810192316801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (7144832225434715827272369130673146745285012245087969338635682171494810192316801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P07AtanP3 * (q11EdgeS002G022082P07AtanDown ^ 2)) = q11EdgeS002G022082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07AtanDown ^ 2) 3 q11EdgeS002G022082P07AtanP3 q11EdgeS002G022082P07AtanP4 q11EdgeS002G022082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_60e8a41f60a64b4d : q11EdgeS002G022082P07AtanP5 = N3.frac (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanP5_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP5 = N3.frac (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_60e8a41f60a64b4d
  have hBridge2 : q11EdgeS002G022082P07AtanP4 = N3.frac (7144832225434715827272369130673146745285012245087969338635682171494810192316801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_632c14e42d502429
  have hBridge3 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge10 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7144832225434715827272369130673146745285012245087969338635682171494810192316801 : Int) * (51700888751553662049 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07AtanP4 * (q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P07AtanP4 * (q11EdgeS002G022082P07AtanDown ^ 2)) = q11EdgeS002G022082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07AtanDown ^ 2) 4 q11EdgeS002G022082P07AtanP4 q11EdgeS002G022082P07AtanP5 q11EdgeS002G022082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55077936e5c250f3 : q11EdgeS002G022082P07AtanP6 = N3.frac (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanP6_exact : (q11EdgeS002G022082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P07AtanP6 = N3.frac (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_55077936e5c250f3
  have hBridge2 : q11EdgeS002G022082P07AtanP5 = N3.frac (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_60e8a41f60a64b4d
  have hBridge3 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7190333007 : Int) * (-7190333007 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51700888751553662049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P07AtanDown ^ 2) = (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanDown) := pow_two q11EdgeS002G022082P07AtanDown
  have hBridge10 : (q11EdgeS002G022082P07AtanDown ^ 2) = N3.frac (51700888751553662049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369394176035715818048803102881799291595050995047238029953907945356725491782414429453149755098785249 : Int) * (51700888751553662049 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P07AtanP5 * (q11EdgeS002G022082P07AtanDown ^ 2)) = N3.frac (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P07AtanP5 * (q11EdgeS002G022082P07AtanDown ^ 2)) = q11EdgeS002G022082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P07AtanDown ^ 2) 5 q11EdgeS002G022082P07AtanP5 q11EdgeS002G022082P07AtanP6 q11EdgeS002G022082P07AtanP5_exact hBridge19
def q11EdgeS002G022082P07AtanSeries : QI := ⟨((-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729 : Rat) / (35 * 2 ^ 468)), ((-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039 : Rat) / (35 * 2 ^ 468))⟩
def q11EdgeS002G022082P07AtanShifted : QI := ⟨((357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287 : Rat) / (3337860107421875 * 2 ^ 468)), ((357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129 : Rat) / (3337860107421875 * 2 ^ 468))⟩
def q11EdgeS002G022082P07AtanPositive : QI := ⟨((3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951 : Rat) / (3337860107421875 * 2 ^ 468)), ((3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273 : Rat) / (3337860107421875 * 2 ^ 468))⟩
def q11EdgeS002G022082P07AtanValue : QI := ⟨((393095039989 : Rat) / 274877906944), ((786190079979 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_92009ae341c43902 : q11EdgeS002G022082P07AtanSeries.lo = N3.frac (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729) (((35 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b265985562cbb36c : q11EdgeS002G022082P07AtanSeries.hi = N3.frac (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039) (((35 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanSeries_exact : atser q11EdgeS002G022082P07AtanRatio = q11EdgeS002G022082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P07AtanRatio q11EdgeS002G022082P07AtanDown q11EdgeS002G022082P07AtanUp q11EdgeS002G022082P07AtanH0 q11EdgeS002G022082P07AtanP6 q11EdgeS002G022082P07AtanSeries
    q11EdgeS002G022082P07AtanDown_exact q11EdgeS002G022082P07AtanUp_exact q11EdgeS002G022082P07AtanH0_exact q11EdgeS002G022082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P07AtanDown = N3.frac (-7190333007) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G022082P07AtanUp = N3.frac (-115045328111) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P07AtanH0 = N3.frac (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8999b4b26f636981
  have hBridge7 : q11EdgeS002G022082P07AtanP6 = N3.frac (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_55077936e5c250f3
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7190333007 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7190333006 rfl
  have hBridge11 : q11EdgeS002G022082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-7190333007 : Int) * (81900971647358497505491168668288924500611237604341520334694675961963816484675222035549583919738118357061680087 : Int) * (((35 * 2 ^ 396 : Nat) : Int) : Int) = (-588895259741372968975660313822602088049275973421616440163116815836477906209450958677265900643209431218853209864430731609 : Int) * 68719476736 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanH0) = N3.frac (-588895259741372968975660313822602088049275973421616440163116815836477906209450958677265900643209431218853209864430731609) (((35 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G022082P07AtanDown) = N3.frac (7190333007) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7190333007) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7190333007 : Int) * (19098007200694373247984728227798124185405435637700369788640743000038055708871957787045217490083388016700675637372315201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (137321031543076425284162387608261467263005691542971062467369148058177834219606820812901904320440280038871135274598920737758139407 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) = N3.frac (137321031543076425284162387608261467263005691542971062467369148058177834219606820812901904320440280038871135274598920737758139407) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137321031543076425284162387608261467263005691542971062467369148058177834219606820812901904320440280038871135274598920737758139407 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10563156272544340406474029816020112866385053195613158651336088312167525709200524677915531101572329233759318098046070825981395339 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) / (13 : Rat)) = N3.frac (10563156272544340406474029816020112866385053195613158651336088312167525709200524677915531101572329233759318098046070825981395339) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt33 : ((-588895259741372968975660313822602088049275973421616440163116815836477906209450958677265900643209431218853209864430731609 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (10563156272544340406474029816020112866385053195613158651336088312167525709200524677915531101572329233759318098046070825981395339 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((35 * 2 ^ 468 : Nat) : Int) : Int) = (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanH0) - (((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) / (13 : Rat))) = N3.frac (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729) (((35 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt38 : ((-588895259741372968975660313822602088049275973421616440163116815836477906209450958677265900643209431218853209864430731609 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (10563156272544340406474029816020112866385053195613158651336088312167525709200524677915531101572329233759318098046070825981395339 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((35 * 2 ^ 468 : Nat) : Int) : Int) = (-2780979236523103930884292809196506895420516132800229266108935048615353814531649921217966150529030384967519542882320088264256315838589078079999 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanH0) + (((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) / (13 : Rat))) = N3.frac (-2780979236523103930884292809196506895420516132800229266108935048615353814531649921217966150529030384967519542882320088264256315838589078079999) (((35 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-115045328111 : Int) * 68719476736 - (-7190333007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS002G022082P07AtanUp - q11EdgeS002G022082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt48 : ((-2780979236523103930884292809196506895420516132800229266108935048615353814531649921217966150529030384967519542882320088264256315838589078079999 : Int) * 1099511627776 + (1 : Int) * ((35 * 2 ^ 468 : Nat) : Int)) * (((35 * 2 ^ 468 : Nat) : Int) : Int) = (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039 : Int) * ((35 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanH0) + (((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P07AtanUp - q11EdgeS002G022082P07AtanDown)) = N3.frac (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039) (((35 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G022082P07AtanSeries.lo = N3.frac (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729) (((35 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92009ae341c43902
  have hBridge53 : q11EdgeS002G022082P07AtanSeries.hi = N3.frac (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039) (((35 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b265985562cbb36c
  have hInt54 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt55 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt56 : (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729 : Int) * ((35 * 2 ^ 468 : Nat) : Int) = (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729 : Int) * ((35 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanH0) - (((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) / (13 : Rat))) = q11EdgeS002G022082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt59 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt60 : (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039 : Int) * ((35 * 2 ^ 468 : Nat) : Int) = (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039 : Int) * ((35 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G022082P07AtanDown * q11EdgeS002G022082P07AtanH0) + (((-q11EdgeS002G022082P07AtanDown) * q11EdgeS002G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P07AtanUp - q11EdgeS002G022082P07AtanDown)) = q11EdgeS002G022082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_228f30ed2f2ca665 : q11EdgeS002G022082P07AtanShifted.lo = N3.frac (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8c49c785daa0a9d : q11EdgeS002G022082P07AtanShifted.hi = N3.frac (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanShifted_exact : atanS q11EdgeS002G022082P07AtanReduced = q11EdgeS002G022082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P07AtanReduced q11EdgeS002G022082P07AtanRatio q11EdgeS002G022082P07AtanIndex q11EdgeS002G022082P07AtanSeries q11EdgeS002G022082P07AtanShifted
    q11EdgeS002G022082P07AtanIndex_exact q11EdgeS002G022082P07AtanRatio_exact q11EdgeS002G022082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G022082P07AtanSeries.lo = N3.frac (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729) (((35 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92009ae341c43902
  have hBridge9 : q11EdgeS002G022082P07AtanSeries.hi = N3.frac (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039) (((35 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b265985562cbb36c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt12 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt13 : ((244978663126864154172 : Int) * ((35 * 2 ^ 468 : Nat) : Int) + (-2780979236523843351823370913024960077507637540700876219832627969720947340713501648017610187256484472144629605928683240531119540796407775753729 : Int) * 1000000000000000000000) * (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) = (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287 : Int) * 1000000000000000000000 * ((35 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G022082P07AtanSeries.lo) = N3.frac (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((35 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt17 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt18 : ((244978663126864154174 : Int) * ((35 * 2 ^ 468 : Nat) : Int) + (-2780979236498843071060735679175195771309264150395160441699396653582612118201271984774666926327430608914108321573967915168344034585085554199039 : Int) * 1000000000000000000000) * (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) = (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129 : Int) * 1000000000000000000000 * ((35 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G022082P07AtanSeries.hi) = N3.frac (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G022082P07AtanShifted.lo = N3.frac (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_228f30ed2f2ca665
  have hBridge21 : q11EdgeS002G022082P07AtanShifted.hi = N3.frac (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8c49c785daa0a9d
  have hInt22 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt23 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt24 : (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) = (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G022082P07AtanSeries.lo) = q11EdgeS002G022082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt27 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt28 : (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) = (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G022082P07AtanSeries.hi) = q11EdgeS002G022082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G022082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_344e080f93e8cf25 : q11EdgeS002G022082P07AtanPositive.lo = N3.frac (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d6f07b31bd23464 : q11EdgeS002G022082P07AtanPositive.hi = N3.frac (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P07AtanPositive_exact : atanP q11EdgeS002G022082P07AtanMagnitude = q11EdgeS002G022082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P07AtanMagnitude q11EdgeS002G022082P07AtanReduced q11EdgeS002G022082P07AtanShifted q11EdgeS002G022082P07AtanPositive
    q11EdgeS002G022082P07AtanReduced_exact q11EdgeS002G022082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P07AtanMagnitude = N3.frac (18509970434022909481) (2622145893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2622145893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622145893749999999 rfl
  have hInt7 : (1 : Int) * 2622145893750000000 < (18509970434022909481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15887824540272909480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P07AtanShifted.lo = N3.frac (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_228f30ed2f2ca665
  have hBridge24 : q11EdgeS002G022082P07AtanShifted.hi = N3.frac (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8c49c785daa0a9d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt32 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt33 : ((157079632679489661923 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) - (357995079222905183255327970342801858773920360510878385189585376705661428457466585339921842901224820505499961230604978939821089568425362506770046973301550129 : Int) * 100000000000000000000) * (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) = (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951 : Int) * 100000000000000000000 * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P07AtanShifted.hi) = N3.frac (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt42 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt43 : ((314159265358979323847 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) - (357995079220520970683613051366833152017433588585112981907778470465387019346570442958285612195853968312621317063826242874979203549555097211723395277037966287 : Int) * 200000000000000000000) * (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) = (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273 : Int) * 200000000000000000000 * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P07AtanShifted.lo) = N3.frac (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P07AtanPositive.lo = N3.frac (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_344e080f93e8cf25
  have hBridge46 : q11EdgeS002G022082P07AtanPositive.hi = N3.frac (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d6f07b31bd23464
  have hInt47 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt48 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt49 : (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) = (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P07AtanShifted.hi) = q11EdgeS002G022082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt52 : (((3337860107421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt53 : (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) = (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P07AtanShifted.lo) = q11EdgeS002G022082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P07AtanValue_exact : atanI q11EdgeS002G022082P07AtanArgument = q11EdgeS002G022082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P07AtanArgument q11EdgeS002G022082P07AtanMagnitude q11EdgeS002G022082P07AtanPositive q11EdgeS002G022082P07AtanValue
    q11EdgeS002G022082P07AtanMagnitude_exact q11EdgeS002G022082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P07AtanArgument = N3.frac (18509970434022909481) (2622145893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2622145893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622145893749999999 rfl
  have hInt7 : (0 : Int) * 2622145893750000000 ≤ (18509970434022909481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18509970434022909481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P07AtanPositive.lo = N3.frac (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_344e080f93e8cf25
  have hBridge10 : q11EdgeS002G022082P07AtanPositive.hi = N3.frac (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273) (((3337860107421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d6f07b31bd23464
  have hInt11 : 0 < ((3337860107421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt12 : (1572380159956 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) ≤ (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 564811778738509089771925610039433365417700384715682144142621396246360707845783429950308989404776743206994079921710654416564379223109686658811877121616510976 rfl
  have hInt13 : (3638009514812492418735822818444649301929758696701771456378915824054358641054509869009004033641105461487853162639361935606371245023940939570005696316601471951 : Int) * 1099511627776 < ((1572380159956 : Int)+1) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1979123756296115027150707717568582504820044377689931066842594300885876800551109301691359688093395736255674745700220968350806726477041609341188122878383489023 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P07AtanPositive.lo) = N3.frac (1572380159956) 1099511627776 := root129_rdn_cert (1572380159956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((3337860107421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 3337860107421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt16 : ((1572380159958 : Int)-1) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) < (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 642345703379592177356241271283352931763317469148392539059204185401128786682469521380568650381872768511544598173982463746996591216270238119308002562668494847 rfl
  have hInt17 : (3638009514814876631320257415095791129270858635265576939011911454106661116220332089876301451888460777338940150193631534068526475170920862978889203541365812273 : Int) * 1099511627776 ≤ (1572380159958 : Int) * ((3337860107421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1901589831655031939566392056324662938474427293257220671926011511731108721714423210261100027116299710951124227447949159020374514483881057880691997437331505152 rfl
  have hBridge18 : (rup q11EdgeS002G022082P07AtanPositive.hi) = N3.frac (1572380159958) 1099511627776 := root129_rup_cert (1572380159958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P07AtanValue.lo = N3.frac (393095039989) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G022082P07AtanValue.hi = N3.frac (786190079979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572380159956 : Int) * 274877906944 = (393095039989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P07AtanPositive.lo) = q11EdgeS002G022082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572380159958 : Int) * 549755813888 = (786190079979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P07AtanPositive.hi) = q11EdgeS002G022082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P07 : EV := ⟨⟨((-96002869597 : Rat) / 137438953472), ((-768022956773 : Rat) / 1099511627776)⟩, ⟨((269936334425 : Rat) / 1099511627776), ((134968167213 : Rat) / 549755813888)⟩, ⟨((393095039989 : Rat) / 274877906944), ((786190079979 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G022082P07AtU_exact : edge q11EdgeS002G022082P07U q11EdgeS002G022082Y = q11EdgeS002G022082P07 := by
  refine q11Edge082_exact q11EdgeS002G022082P07U q11EdgeS002G022082Y q11EdgeS002G022082P07LogArgument q11EdgeS002G022082P07AtanArgument q11EdgeS002G022082P07LogValue q11EdgeS002G022082P07AtanValue q11EdgeS002G022082P07
    q11EdgeS002G022082P07LogArgument_exact q11EdgeS002G022082P07AtanArgument_exact q11EdgeS002G022082P07LogValue_exact q11EdgeS002G022082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P07U = N3.frac (795928728662985107683) (628878820057257600625) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (628878820057257600625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628878820057257600624 rfl
  have hInt18 : (0 : Int) * 628878820057257600625 ≤ (795928728662985107683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795928728662985107683 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P07LogValue.lo = N3.frac (269936334425) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082P07LogValue.hi = N3.frac (134968167213) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269936334425 : Int) * (1099511627776 : Int) = (269936334425 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) = N3.frac (269936334425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (134968167213 : Int) * (549755813888 : Int) = (134968167213 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) = N3.frac (134968167213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P07AtanValue.lo = N3.frac (393095039989) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G022082P07AtanValue.hi = N3.frac (786190079979) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269936334425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829575293351 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829575293351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691459575115005501985741864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (795928728662985107683 : Int) * (-829575293351 : Int) * (691459575115005501985741864960000 : Int) = (-660282808567084352721469048915733 : Int) * 628878820057257600625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) - (1 : Rat))) = N3.frac (-660282808567084352721469048915733) (691459575115005501985741864960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (393095039989 : Int) * (2160811172234392193705443328 : Int) = (554029492916348512403203125 : Int) * 1006206112091612161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.lo) = N3.frac (554029492916348512403203125) (2160811172234392193705443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691459575115005501985741864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691459575115005501985741864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-660282808567084352721469048915733 : Int) * 2160811172234392193705443328 + (554029492916348512403203125 : Int) * 691459575115005501985741864960000) * (691459575115005501985741864960000 : Int) = (-482993370833852828752444048915733 : Int) * 691459575115005501985741864960000 * 2160811172234392193705443328 := rfl
  have hBridge57 : ((q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.lo)) = N3.frac (-482993370833852828752444048915733) (691459575115005501985741864960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((134968167213 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414787646675 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414787646675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628878820057257600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13829191502300110039714837299200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (795928728662985107683 : Int) * (-414787646675 : Int) * (13829191502300110039714837299200 : Int) = (-13205656171325768479856121276161 : Int) * 628878820057257600625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) - (1 : Rat))) = N3.frac (-13205656171325768479856121276161) (13829191502300110039714837299200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (786190079979 : Int) * (4321622344468784387410886656 : Int) = (1108058985834106428224296875 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.hi) = N3.frac (1108058985834106428224296875) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13829191502300110039714837299200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13829191502300110039714837299200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13205656171325768479856121276161 : Int) * 4321622344468784387410886656 + (1108058985834106428224296875 : Int) * 13829191502300110039714837299200) * (13829191502300110039714837299200 : Int) = (-9659867416656627909538371276161 : Int) * 13829191502300110039714837299200 * 4321622344468784387410886656 := rfl
  have hBridge77 : ((q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.hi)) = N3.frac (-9659867416656627909538371276161) (13829191502300110039714837299200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691459575115005501985741864960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-768022956776 : Int) * 691459575115005501985741864960000 ≤ (-482993370833852828752444048915733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356469693375674958765950282760192 rfl
  have hInt80 : (-482993370833852828752444048915733 : Int) * 1099511627776 < ((-768022956776 : Int)+1) * 691459575115005501985741864960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334989881739330543219791582199807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.lo))) = N3.frac (-768022956776) 1099511627776 := root129_rdn_cert (-768022956776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13829191502300110039714837299200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-768022956773 : Int)-1) * 13829191502300110039714837299200 < (-9659867416656627909538371276161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1932566131665231746300970532863 rfl
  have hInt84 : (-9659867416656627909538371276161 : Int) * 1099511627776 ≤ (-768022956773 : Int) * 13829191502300110039714837299200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11896625370634878293413866766336 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.hi))) = N3.frac (-768022956773) 1099511627776 := root129_rup_cert (-768022956773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P07.g.lo = N3.frac (-96002869597) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-768022956776 : Int) * 137438953472 = (-96002869597 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.lo))) = q11EdgeS002G022082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P07.g.hi = N3.frac (-768022956773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-768022956773 : Int) * 1099511627776 = (-768022956773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P07AtanValue.hi))) = q11EdgeS002G022082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P07.l.lo = N3.frac (269936334425) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269936334425 : Int) * 1099511627776 = (269936334425 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.lo) = q11EdgeS002G022082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P07.l.hi = N3.frac (134968167213) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (134968167213 : Int) * 549755813888 = (134968167213 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P07LogValue.hi) = q11EdgeS002G022082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P07.a.lo = N3.frac (393095039989) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (393095039989 : Int) * 274877906944 = (393095039989 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G022082P07AtanValue.lo = q11EdgeS002G022082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P07.a.hi = N3.frac (786190079979) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (786190079979 : Int) * 549755813888 = (786190079979 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G022082P07AtanValue.hi = q11EdgeS002G022082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P07_exact : edge (q11EdgeS002G022082X - pinnedEdge 7) q11EdgeS002G022082Y = q11EdgeS002G022082P07 := by
  rw [q11EdgeS002G022082P07U_exact]
  exact q11EdgeS002G022082P07AtU_exact

end Li2Lean.P0.Q11Data
end
