/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G005.Coordinates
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
def q11EdgeS000G005082P06U : Rat := ((109873400906951702769 : Rat) / 78126390273907405000)
def q11EdgeS000G005082P06LogArgument : Rat := ((12072733815562690148139342855588522267361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082P06AtanArgument : Rat := ((109873400906951702769 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082P06U_exact : q11EdgeS000G005082X - pinnedEdge 6 = q11EdgeS000G005082P06U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (32 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (109873400906951702769 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 6) = N3.frac (109873400906951702769) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P06U = N3.frac (109873400906951702769) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109873400906951702769 : Int) * 78126390273907405000 = (109873400906951702769 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 6) = q11EdgeS000G005082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P06LogArgument_exact : q11EdgeS000G005082P06U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P06LogArgument := by
  have hBridge1 : q11EdgeS000G005082P06U = N3.frac (109873400906951702769) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109873400906951702769 : Int) * (109873400906951702769 : Int) * (6103732857230893568861166513834025000000 : Int) = (12072164226859735260600280355588522267361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082P06U * q11EdgeS000G005082P06U) = N3.frac (12072164226859735260600280355588522267361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06U ^ 2) = (q11EdgeS000G005082P06U * q11EdgeS000G005082P06U) := pow_two q11EdgeS000G005082P06U
  have hBridge8 : (q11EdgeS000G005082P06U ^ 2) = N3.frac (12072164226859735260600280355588522267361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12072164226859735260600280355588522267361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (12072733815562690148139342855588522267361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P06U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (12072733815562690148139342855588522267361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P06LogArgument = N3.frac (12072733815562690148139342855588522267361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12072733815562690148139342855588522267361 : Int) * 6103732857230893568861166513834025000000 = (12072733815562690148139342855588522267361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P06U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P06AtanArgument_exact : q11EdgeS000G005082P06U / q11EdgeS000G005082Y = q11EdgeS000G005082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P06U = N3.frac (109873400906951702769) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109873400906951702769 : Int) * 15625278054781481 * (754711006250000000 : Int) = (109873400906951702769 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P06U / q11EdgeS000G005082Y) = N3.frac (109873400906951702769) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P06AtanArgument = N3.frac (109873400906951702769) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109873400906951702769 : Int) * 754711006250000000 = (109873400906951702769 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P06U / q11EdgeS000G005082Y) = q11EdgeS000G005082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P06LogK : Int := 1
def q11EdgeS000G005082P06LogDown : Rat := ((8495128821 : Rat) / 8589934592)
def q11EdgeS000G005082P06LogUp : Rat := ((1087376489089 : Rat) / 1099511627776)
def q11EdgeS000G005082P06LogY : Rat := ((-94805771 : Rat) / 17085063413)
theorem q11EdgeS000G005082P06LogK_exact : logRed q11EdgeS000G005082P06LogArgument = q11EdgeS000G005082P06LogK := by
  have hBridge1 : q11EdgeS000G005082P06LogArgument = N3.frac (12072733815562690148139342855588522267361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-897366258671514705343432386341964593759 : Int) * 12072733815562690148139342855588522267361 + (1774924333913841390057521022432667616718 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P06LogArgument.num = (12072733815562690148139342855588522267361 : Int) ∧ q11EdgeS000G005082P06LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (-897366258671514705343432386341964593759) (1774924333913841390057521022432667616718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12072733815562690148139342855588522267361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12072733815562690148139342855588522267361 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12072733815562690148139342855588522267361 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12207465714461787137722333027668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12072733815562690148139342855588522267361 : Int) * 1 * (12207465714461787137722333027668050000000 : Int) = (12072733815562690148139342855588522267361 : Int) * 6103732857230893568861166513834025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P06LogArgument / pow2z (1 : Int)) = N3.frac (12072733815562690148139342855588522267361) (12207465714461787137722333027668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12207465714461787137722333027668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12207465714461787137722333027668049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12072733815562690148139342855588522267361 : Int) * 3 ≤ (4 : Int) * 12207465714461787137722333027668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12611661411159078106471303543906633197917 rfl
  have hBridge42 : (q11EdgeS000G005082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12207465714461787137722333027668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12207465714461787137722333027668049999999 rfl
  have hInt45 : (2 : Int) * 12207465714461787137722333027668050000000 ≤ (12072733815562690148139342855588522267361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11803270017764496168973362511429466802083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12072733815562690148139342855588522267361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G005082P06LogDown_exact : rdn (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK) = q11EdgeS000G005082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogArgument = N3.frac (12072733815562690148139342855588522267361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12207465714461787137722333027668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12072733815562690148139342855588522267361 : Int) * 1 * (12207465714461787137722333027668050000000 : Int) = (12072733815562690148139342855588522267361 : Int) * 6103732857230893568861166513834025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK) = N3.frac (12072733815562690148139342855588522267361) (12207465714461787137722333027668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12207465714461787137722333027668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087376489088 : Int) * 12207465714461787137722333027668050000000 ≤ (12072733815562690148139342855588522267361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2101200799700228181102843737276985819136 rfl
  have hInt18 : (12072733815562690148139342855588522267361 : Int) * 1099511627776 < ((1087376489088 : Int)+1) * 12207465714461787137722333027668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10106264914761558956619489290391064180863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK)) = N3.frac (1087376489088) 1099511627776 := root129_rdn_cert (1087376489088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P06LogDown = N3.frac (8495128821) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087376489088 : Int) * 8589934592 = (8495128821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK)) = q11EdgeS000G005082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P06LogUp_exact : rup (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK) = q11EdgeS000G005082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogArgument = N3.frac (12072733815562690148139342855588522267361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12207465714461787137722333027668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12072733815562690148139342855588522267361 : Int) * 1 * (12207465714461787137722333027668050000000 : Int) = (12072733815562690148139342855588522267361 : Int) * 6103732857230893568861166513834025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK) = N3.frac (12072733815562690148139342855588522267361) (12207465714461787137722333027668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12207465714461787137722333027668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087376489089 : Int)-1) * 12207465714461787137722333027668050000000 < (12072733815562690148139342855588522267361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2101200799700228181102843737276985819135 rfl
  have hInt18 : (12072733815562690148139342855588522267361 : Int) * 1099511627776 ≤ (1087376489089 : Int) * 12207465714461787137722333027668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10106264914761558956619489290391064180864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK)) = N3.frac (1087376489089) 1099511627776 := root129_rup_cert (1087376489089 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P06LogUp = N3.frac (1087376489089) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087376489089 : Int) * 1099511627776 = (1087376489089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P06LogArgument / pow2z q11EdgeS000G005082P06LogK)) = q11EdgeS000G005082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P06LogY_exact : logCoordinate q11EdgeS000G005082P06LogDown = q11EdgeS000G005082P06LogY := by
  have hBridge1 : q11EdgeS000G005082P06LogDown = N3.frac (8495128821) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((8495128821 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-94805771 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P06LogDown - (1 : Rat)) = N3.frac (-94805771) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((8495128821 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (17085063413 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P06LogDown + (1 : Rat)) = N3.frac (17085063413) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-94805771 : Int) * 8589934592 * (17085063413 : Int) = (-94805771 : Int) * 8589934592 * (17085063413 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P06LogDown - (1 : Rat)) / (q11EdgeS000G005082P06LogDown + (1 : Rat))) = N3.frac (-94805771) (17085063413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P06LogDown = ((q11EdgeS000G005082P06LogDown - (1 : Rat)) / (q11EdgeS000G005082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P06LogDown = N3.frac (-94805771) (17085063413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt23 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-94805771 : Int) * 17085063413 = (-94805771 : Int) * 17085063413 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P06LogDown = q11EdgeS000G005082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P06LogH0 : Rat := ((7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612 : Rat) / 7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785)
def q11EdgeS000G005082P06LogH1 : Rat := ((8385380390399428733016670658278762271894539139820806705157955485720692469644879686147 : Rat) / 25155676406470699714355604136934870186009490529350456765774486503012280465804052364265)
def q11EdgeS000G005082P06LogH2 : Rat := ((17236233033243445174237014236991802592084020222693888275652374112 : Rat) / 86179269676060055830369070835037877611257417387720874134171091185)
def q11EdgeS000G005082P06LogH3 : Rat := ((8435522264573540606847110795203414701994175 : Rat) / 59047241679326892842670323869173532666238373)
def q11EdgeS000G005082P06LogH4 : Rat := ((3210974203296477434228 : Rat) / 28898039790796889648331)
def q11EdgeS000G005082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P06LogP1 : Rat := ((8988134214904441 : Rat) / 291899391826231208569)
def q11EdgeS000G005082P06LogP2 : Rat := ((80786556665135871990106761522481 : Rat) / 85205254948523654895628172971390379027761)
def q11EdgeS000G005082P06LogP3 : Rat := ((726120414066224146089775005951554355763088238121 : Rat) / 24871362099873031985676499519491450970059860717956962232084009)
def q11EdgeS000G005082P06LogP4 : Rat := ((6526467737809209182680910879468801527672771244437062461068395361 : Rat) / 7259935470842914780477807831727235262917601884372426195028711833481177623608673121)
def q11EdgeS000G005082P06LogP5 : Rat := ((58660767976672939466389170282831470873188745340810007173073788547634141822698201 : Rat) / 2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849)
def q11EdgeS000G005082P06LogP6 : Rat := ((527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641 : Rat) / 618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081)
theorem q11EdgeS000G005082P06LogH6_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 6 0 = q11EdgeS000G005082P06LogH6 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P06LogH5_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 5 1 = q11EdgeS000G005082P06LogH5 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8988134214904441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 291899391826231208569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH6)) = q11EdgeS000G005082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 5 0 q11EdgeS000G005082P06LogH6 q11EdgeS000G005082P06LogH5 q11EdgeS000G005082P06LogH6_exact hBridge32
theorem q11EdgeS000G005082P06LogH4_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 4 2 = q11EdgeS000G005082P06LogH4 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH4 = N3.frac (3210974203296477434228) (28898039790796889648331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3210893310088543294259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8988134214904441 : Int) * (1 : Int) * (3210893310088543294259 : Int) = (8988134214904441 : Int) * 291899391826231208569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH5) = N3.frac (8988134214904441) (3210893310088543294259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3210893310088543294259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28898039790796889648331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3210893310088543294259 + (8988134214904441 : Int) * 9) * (28898039790796889648331 : Int) = (3210974203296477434228 : Int) * 9 * 3210893310088543294259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH5)) = N3.frac (3210974203296477434228) (28898039790796889648331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28898039790796889648331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28898039790796889648331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3210974203296477434228 : Int) * 28898039790796889648331 = (3210974203296477434228 : Int) * 28898039790796889648331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH5)) = q11EdgeS000G005082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 4 1 q11EdgeS000G005082P06LogH5 q11EdgeS000G005082P06LogH4 q11EdgeS000G005082P06LogH5_exact hBridge32
theorem q11EdgeS000G005082P06LogH3_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 3 3 = q11EdgeS000G005082P06LogH3 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH3 = N3.frac (8435522264573540606847110795203414701994175) (59047241679326892842670323869173532666238373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P06LogH4 = N3.frac (3210974203296477434228) (28898039790796889648331) := rfl
  have hInt19 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28898039790796889648331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8435320239903841834667189124167647523748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8988134214904441 : Int) * (3210974203296477434228 : Int) * (8435320239903841834667189124167647523748339 : Int) = (28860667099824597131667290823882606548 : Int) * 291899391826231208569 * 28898039790796889648331 := rfl
  have hBridge23 : ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH4) = N3.frac (28860667099824597131667290823882606548) (8435320239903841834667189124167647523748339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8435320239903841834667189124167647523748339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59047241679326892842670323869173532666238373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8435320239903841834667189124167647523748339 + (28860667099824597131667290823882606548 : Int) * 7) * (59047241679326892842670323869173532666238373 : Int) = (8435522264573540606847110795203414701994175 : Int) * 7 * 8435320239903841834667189124167647523748339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH4)) = N3.frac (8435522264573540606847110795203414701994175) (59047241679326892842670323869173532666238373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59047241679326892842670323869173532666238373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59047241679326892842670323869173532666238373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8435522264573540606847110795203414701994175 : Int) * 59047241679326892842670323869173532666238373 = (8435522264573540606847110795203414701994175 : Int) * 59047241679326892842670323869173532666238373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH4)) = q11EdgeS000G005082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 3 2 q11EdgeS000G005082P06LogH4 q11EdgeS000G005082P06LogH3 q11EdgeS000G005082P06LogH4_exact hBridge32
theorem q11EdgeS000G005082P06LogH2_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 2 4 = q11EdgeS000G005082P06LogH2 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH2 = N3.frac (17236233033243445174237014236991802592084020222693888275652374112) (86179269676060055830369070835037877611257417387720874134171091185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P06LogH3 = N3.frac (8435522264573540606847110795203414701994175) (59047241679326892842670323869173532666238373) := rfl
  have hInt19 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59047241679326892842670323869173532666238373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17235853935212011166073814167007575522251483477544174826834218237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8988134214904441 : Int) * (8435522264573540606847110795203414701994175 : Int) * (17235853935212011166073814167007575522251483477544174826834218237 : Int) = (75819606286801632640013996845413966507349029942689763631175 : Int) * 291899391826231208569 * 59047241679326892842670323869173532666238373 := rfl
  have hBridge23 : ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH3) = N3.frac (75819606286801632640013996845413966507349029942689763631175) (17235853935212011166073814167007575522251483477544174826834218237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17235853935212011166073814167007575522251483477544174826834218237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86179269676060055830369070835037877611257417387720874134171091185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17235853935212011166073814167007575522251483477544174826834218237 + (75819606286801632640013996845413966507349029942689763631175 : Int) * 5) * (86179269676060055830369070835037877611257417387720874134171091185 : Int) = (17236233033243445174237014236991802592084020222693888275652374112 : Int) * 5 * 17235853935212011166073814167007575522251483477544174826834218237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH3)) = N3.frac (17236233033243445174237014236991802592084020222693888275652374112) (86179269676060055830369070835037877611257417387720874134171091185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86179269676060055830369070835037877611257417387720874134171091185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86179269676060055830369070835037877611257417387720874134171091185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17236233033243445174237014236991802592084020222693888275652374112 : Int) * 86179269676060055830369070835037877611257417387720874134171091185 = (17236233033243445174237014236991802592084020222693888275652374112 : Int) * 86179269676060055830369070835037877611257417387720874134171091185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH3)) = q11EdgeS000G005082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 2 3 q11EdgeS000G005082P06LogH3 q11EdgeS000G005082P06LogH2 q11EdgeS000G005082P06LogH3_exact hBridge32
theorem q11EdgeS000G005082P06LogH1_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 1 5 = q11EdgeS000G005082P06LogH1 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH1 = N3.frac (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147) (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P06LogH2 = N3.frac (17236233033243445174237014236991802592084020222693888275652374112) (86179269676060055830369070835037877611257417387720874134171091185) := rfl
  have hInt19 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86179269676060055830369070835037877611257417387720874134171091185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8988134214904441 : Int) * (17236233033243445174237014236991802592084020222693888275652374112 : Int) * (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) = (154921575862161564802612633805543224708963370654449899793318049932314376862231392 : Int) * 291899391826231208569 * 86179269676060055830369070835037877611257417387720874134171091185 := rfl
  have hBridge23 : ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH2) = N3.frac (154921575862161564802612633805543224708963370654449899793318049932314376862231392) (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 + (154921575862161564802612633805543224708963370654449899793318049932314376862231392 : Int) * 3) * (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) = (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147 : Int) * 3 * 25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH2)) = N3.frac (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147) (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147 : Int) * 25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 = (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147 : Int) * 25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH2)) = q11EdgeS000G005082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 1 4 q11EdgeS000G005082P06LogH2 q11EdgeS000G005082P06LogH1 q11EdgeS000G005082P06LogH2_exact hBridge32
theorem q11EdgeS000G005082P06LogH0_exact : hsum (q11EdgeS000G005082P06LogY ^ 2) 0 6 = q11EdgeS000G005082P06LogH0 := by
  have hBridge1 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt2 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge6 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge8 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P06LogH0 = N3.frac (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612) (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P06LogH1 = N3.frac (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147) (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265) := rfl
  have hInt19 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8988134214904441 : Int) * (8385380390399428733016670658278762271894539139820806705157955485720692469644879686147 : Int) * (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) = (75368924391937864346955058698763576152431979870340091449869500212714910851648008354909517161676478827 : Int) * 291899391826231208569 * 25155676406470699714355604136934870186009490529350456765774486503012280465804052364265 := rfl
  have hBridge23 : ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH1) = N3.frac (75368924391937864346955058698763576152431979870340091449869500212714910851648008354909517161676478827) (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 + (75368924391937864346955058698763576152431979870340091449869500212714910851648008354909517161676478827 : Int) * 1) * (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) = (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612 : Int) * 1 * 7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH1)) = N3.frac (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612) (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612 : Int) * 7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 = (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612 : Int) * 7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P06LogY ^ 2) * q11EdgeS000G005082P06LogH1)) = q11EdgeS000G005082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 0 5 q11EdgeS000G005082P06LogH1 q11EdgeS000G005082P06LogH0 q11EdgeS000G005082P06LogH1_exact hBridge32
theorem q11EdgeS000G005082P06LogP0_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P06LogP0 := by
  have hBridge1 : q11EdgeS000G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P06LogP1_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P06LogP1 := by
  have hBridge1 : q11EdgeS000G005082P06LogP1 = N3.frac (8988134214904441) (291899391826231208569) := rfl
  have hBridge2 : q11EdgeS000G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt4 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge8 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge10 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8988134214904441 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 1 * 291899391826231208569 := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogP0 * (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8988134214904441 : Int) * 291899391826231208569 = (8988134214904441 : Int) * 291899391826231208569 := rfl
  have hBridge19 : (q11EdgeS000G005082P06LogP0 * (q11EdgeS000G005082P06LogY ^ 2)) = q11EdgeS000G005082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 0 q11EdgeS000G005082P06LogP0 q11EdgeS000G005082P06LogP1 q11EdgeS000G005082P06LogP0_exact hBridge19
theorem q11EdgeS000G005082P06LogP2_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P06LogP2 := by
  have hBridge1 : q11EdgeS000G005082P06LogP2 = N3.frac (80786556665135871990106761522481) (85205254948523654895628172971390379027761) := rfl
  have hBridge2 : q11EdgeS000G005082P06LogP1 = N3.frac (8988134214904441) (291899391826231208569) := rfl
  have hBridge3 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt4 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge8 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge10 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge9.trans hBridge8
  have hInt11 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85205254948523654895628172971390379027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8988134214904441 : Int) * (8988134214904441 : Int) * (85205254948523654895628172971390379027761 : Int) = (80786556665135871990106761522481 : Int) * 291899391826231208569 * 291899391826231208569 := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogP1 * (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (80786556665135871990106761522481) (85205254948523654895628172971390379027761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85205254948523654895628172971390379027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85205254948523654895628172971390379027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80786556665135871990106761522481 : Int) * 85205254948523654895628172971390379027761 = (80786556665135871990106761522481 : Int) * 85205254948523654895628172971390379027761 := rfl
  have hBridge19 : (q11EdgeS000G005082P06LogP1 * (q11EdgeS000G005082P06LogY ^ 2)) = q11EdgeS000G005082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 1 q11EdgeS000G005082P06LogP1 q11EdgeS000G005082P06LogP2 q11EdgeS000G005082P06LogP1_exact hBridge19
theorem q11EdgeS000G005082P06LogP3_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P06LogP3 := by
  have hBridge1 : q11EdgeS000G005082P06LogP3 = N3.frac (726120414066224146089775005951554355763088238121) (24871362099873031985676499519491450970059860717956962232084009) := rfl
  have hBridge2 : q11EdgeS000G005082P06LogP2 = N3.frac (80786556665135871990106761522481) (85205254948523654895628172971390379027761) := rfl
  have hBridge3 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt4 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge8 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge10 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge9.trans hBridge8
  have hInt11 : (85205254948523654895628172971390379027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24871362099873031985676499519491450970059860717956962232084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80786556665135871990106761522481 : Int) * (8988134214904441 : Int) * (24871362099873031985676499519491450970059860717956962232084009 : Int) = (726120414066224146089775005951554355763088238121 : Int) * 85205254948523654895628172971390379027761 * 291899391826231208569 := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogP2 * (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (726120414066224146089775005951554355763088238121) (24871362099873031985676499519491450970059860717956962232084009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24871362099873031985676499519491450970059860717956962232084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24871362099873031985676499519491450970059860717956962232084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (726120414066224146089775005951554355763088238121 : Int) * 24871362099873031985676499519491450970059860717956962232084009 = (726120414066224146089775005951554355763088238121 : Int) * 24871362099873031985676499519491450970059860717956962232084009 := rfl
  have hBridge19 : (q11EdgeS000G005082P06LogP2 * (q11EdgeS000G005082P06LogY ^ 2)) = q11EdgeS000G005082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 2 q11EdgeS000G005082P06LogP2 q11EdgeS000G005082P06LogP3 q11EdgeS000G005082P06LogP2_exact hBridge19
theorem q11EdgeS000G005082P06LogP4_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P06LogP4 := by
  have hBridge1 : q11EdgeS000G005082P06LogP4 = N3.frac (6526467737809209182680910879468801527672771244437062461068395361) (7259935470842914780477807831727235262917601884372426195028711833481177623608673121) := rfl
  have hBridge2 : q11EdgeS000G005082P06LogP3 = N3.frac (726120414066224146089775005951554355763088238121) (24871362099873031985676499519491450970059860717956962232084009) := rfl
  have hBridge3 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt4 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge8 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge10 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge9.trans hBridge8
  have hInt11 : (24871362099873031985676499519491450970059860717956962232084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7259935470842914780477807831727235262917601884372426195028711833481177623608673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (726120414066224146089775005951554355763088238121 : Int) * (8988134214904441 : Int) * (7259935470842914780477807831727235262917601884372426195028711833481177623608673121 : Int) = (6526467737809209182680910879468801527672771244437062461068395361 : Int) * 24871362099873031985676499519491450970059860717956962232084009 * 291899391826231208569 := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogP3 * (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (6526467737809209182680910879468801527672771244437062461068395361) (7259935470842914780477807831727235262917601884372426195028711833481177623608673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7259935470842914780477807831727235262917601884372426195028711833481177623608673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7259935470842914780477807831727235262917601884372426195028711833481177623608673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6526467737809209182680910879468801527672771244437062461068395361 : Int) * 7259935470842914780477807831727235262917601884372426195028711833481177623608673121 = (6526467737809209182680910879468801527672771244437062461068395361 : Int) * 7259935470842914780477807831727235262917601884372426195028711833481177623608673121 := rfl
  have hBridge19 : (q11EdgeS000G005082P06LogP3 * (q11EdgeS000G005082P06LogY ^ 2)) = q11EdgeS000G005082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 3 q11EdgeS000G005082P06LogP3 q11EdgeS000G005082P06LogP4 q11EdgeS000G005082P06LogP3_exact hBridge19
theorem q11EdgeS000G005082P06LogP5_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P06LogP5 := by
  have hBridge1 : q11EdgeS000G005082P06LogP5 = N3.frac (58660767976672939466389170282831470873188745340810007173073788547634141822698201) (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849) := rfl
  have hBridge2 : q11EdgeS000G005082P06LogP4 = N3.frac (6526467737809209182680910879468801527672771244437062461068395361) (7259935470842914780477807831727235262917601884372426195028711833481177623608673121) := rfl
  have hBridge3 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt4 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge8 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge10 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge9.trans hBridge8
  have hInt11 : (7259935470842914780477807831727235262917601884372426195028711833481177623608673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6526467737809209182680910879468801527672771244437062461068395361 : Int) * (8988134214904441 : Int) * (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 : Int) = (58660767976672939466389170282831470873188745340810007173073788547634141822698201 : Int) * 7259935470842914780477807831727235262917601884372426195028711833481177623608673121 * 291899391826231208569 := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogP4 * (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (58660767976672939466389170282831470873188745340810007173073788547634141822698201) (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58660767976672939466389170282831470873188745340810007173073788547634141822698201 : Int) * 2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 = (58660767976672939466389170282831470873188745340810007173073788547634141822698201 : Int) * 2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 := rfl
  have hBridge19 : (q11EdgeS000G005082P06LogP4 * (q11EdgeS000G005082P06LogY ^ 2)) = q11EdgeS000G005082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 4 q11EdgeS000G005082P06LogP4 q11EdgeS000G005082P06LogP5 q11EdgeS000G005082P06LogP4_exact hBridge19
theorem q11EdgeS000G005082P06LogP6_exact : (q11EdgeS000G005082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P06LogP6 := by
  have hBridge1 : q11EdgeS000G005082P06LogP6 = N3.frac (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641) (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081) := rfl
  have hBridge2 : q11EdgeS000G005082P06LogP5 = N3.frac (58660767976672939466389170282831470873188745340810007173073788547634141822698201) (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849) := rfl
  have hBridge3 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hInt4 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge8 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge10 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge9.trans hBridge8
  have hInt11 : (2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58660767976672939466389170282831470873188745340810007173073788547634141822698201 : Int) * (8988134214904441 : Int) * (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 : Int) = (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641 : Int) * 2119170748636730339293864335321062943451099847262168297509549700924975836126584172805522690874295173849 * 291899391826231208569 := rfl
  have hBridge15 : (q11EdgeS000G005082P06LogP5 * (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641) (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641 : Int) * 618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 = (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641 : Int) * 618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 := rfl
  have hBridge19 : (q11EdgeS000G005082P06LogP5 * (q11EdgeS000G005082P06LogY ^ 2)) = q11EdgeS000G005082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06LogY ^ 2) 5 q11EdgeS000G005082P06LogP5 q11EdgeS000G005082P06LogP6 q11EdgeS000G005082P06LogP5_exact hBridge19
def q11EdgeS000G005082P06LogPositive : QI := ⟨((749920782429 : Rat) / 1099511627776), ((749920782431 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P06LogPositive_exact : logPos q11EdgeS000G005082P06LogArgument q11EdgeS000G005082P06LogK = q11EdgeS000G005082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P06LogArgument q11EdgeS000G005082P06LogK q11EdgeS000G005082P06LogDown q11EdgeS000G005082P06LogUp q11EdgeS000G005082P06LogY q11EdgeS000G005082P06LogH0 q11EdgeS000G005082P06LogP6 q11EdgeS000G005082P06LogPositive
    q11EdgeS000G005082P06LogDown_exact q11EdgeS000G005082P06LogUp_exact q11EdgeS000G005082P06LogY_exact q11EdgeS000G005082P06LogH0_exact q11EdgeS000G005082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06LogDown = N3.frac (8495128821) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G005082P06LogUp = N3.frac (1087376489089) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P06LogY = N3.frac (-94805771) (17085063413) := rfl
  have hBridge7 : q11EdgeS000G005082P06LogH0 = N3.frac (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612) (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785) := rfl
  have hBridge8 : q11EdgeS000G005082P06LogP6 = N3.frac (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641) (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (8495128821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8495128820 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (17085063413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17085063412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-94805771 : Int) * 1 < (0 : Int) * 17085063413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94805770 rfl
  have hBridge16 : q11EdgeS000G005082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082P06LogY) = N3.frac (94805771) (17085063413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-94805771) (17085063413))
  have hInt18 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-94805771 : Int) * (7343002012950662563517586876946181862634213402743283490962039583205253987089465806779491033396594453865612 : Int) * (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) = (-696158967292339549295121295928364896993252692625610506432227694418292755496840851789866674408750885973053276046852 : Int) * 17085063413 * 7342926644026270625653239921887483099058060970763413150870589713705041272178614158771136123879432777386785 := rfl
  have hBridge22 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0) = N3.frac (-696158967292339549295121295928364896993252692625610506432227694418292755496840851789866674408750885973053276046852) (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-696158967292339549295121295928364896993252692625610506432227694418292755496840851789866674408750885973053276046852 : Int) * (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) = (-1392317934584679098590242591856729793986505385251221012864455388836585510993681703579733348817501771946106552093704 : Int) * 1 * 125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) = N3.frac (-1392317934584679098590242591856729793986505385251221012864455388836585510993681703579733348817501771946106552093704) (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10568558017739348389145829457634959575156215873012471386330103165723395334278069469567580765584208900058722921390486488534850586592453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94805771 : Int) * (527250855723704804755393454502110087711026595625485217970677482089213829258932793068611997610641 : Int) * (10568558017739348389145829457634959575156215873012471386330103165723395334278069469567580765584208900058722921390486488534850586592453 : Int) = (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * 17085063413 * 618584652703000675081300586896157022484691194105342673938256992627024985469281001232159767669702175079584114704303233512081 := rfl
  have hBridge32 : ((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) = N3.frac (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211) (10568558017739348389145829457634959575156215873012471386330103165723395334278069469567580765584208900058722921390486488534850586592453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (17085063413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-94805771 : Int) * (-94805771 : Int) * (291899391826231208569 : Int) = (8988134214904441 : Int) * 17085063413 * 17085063413 := rfl
  have hBridge37 : (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) = N3.frac (8988134214904441) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082P06LogY ^ 2) = (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogY) := pow_two q11EdgeS000G005082P06LogY
  have hBridge39 : (q11EdgeS000G005082P06LogY ^ 2) = N3.frac (8988134214904441) (291899391826231208569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 291899391826231208569 - (8988134214904441 : Int) * 1) * (291899391826231208569 : Int) = (291890403692016304128 : Int) * 1 * 291899391826231208569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2)) = N3.frac (291890403692016304128) (291899391826231208569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10568558017739348389145829457634959575156215873012471386330103165723395334278069469567580765584208900058722921390486488534850586592453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (291899391826231208569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10568232591854329777815139473635760541244908495217224813767902367526550204423496545453726452356267604563137160800532756501696438337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (291890403692016304128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * 291899391826231208569 * (10568232591854329777815139473635760541244908495217224813767902367526550204423496545453726452356267604563137160800532756501696438337536 : Int) = (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * 10568558017739348389145829457634959575156215873012471386330103165723395334278069469567580765584208900058722921390486488534850586592453 * (291890403692016304128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))) = N3.frac (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211) (10568232591854329777815139473635760541244908495217224813767902367526550204423496545453726452356267604563137160800532756501696438337536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10568232591854329777815139473635760541244908495217224813767902367526550204423496545453726452356267604563137160800532756501696438337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * (5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 : Int) = (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * 1 * 10568232591854329777815139473635760541244908495217224813767902367526550204423496545453726452356267604563137160800532756501696438337536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2)))) = N3.frac (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211) (5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G005082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G005082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G005082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087376489089 : Int) * 8589934592 - (8495128821 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS000G005082P06LogUp - q11EdgeS000G005082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087376489088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8495128821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (1087376489088 : Int) = (1 : Int) * 1099511627776 * (8495128821 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082P06LogUp - q11EdgeS000G005082P06LogDown) / q11EdgeS000G005082P06LogDown) = N3.frac (1) (1087376489088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1392317934584679098590242591856729793986505385251221012864455388836585510993681703579733348817501771946106552093704 : Int) * 5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 - (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * 125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205) * (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) = (-67734040665592721829267123801756918144568703655137247655267465355262302139434109436411975712776976265935806999716052281973016439307057 : Int) * 125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 * 5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) = N3.frac (-67734040665592721829267123801756918144568703655137247655267465355262302139434109436411975712776976265935806999716052281973016439307057) (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-67734040665592721829267123801756918144568703655137247655267465355262302139434109436411975712776976265935806999716052281973016439307057 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040) * (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 : Int) = (396981255532213546258127321893222996449196918845295870015907108661069603437609909765891501718776769911111033715457129059716717837144882405500994557343 : Int) * 6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogK : Rat) * L2.lo)) = N3.frac (396981255532213546258127321893222996449196918845295870015907108661069603437609909765891501718776769911111033715457129059716717837144882405500994557343) (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1392317934584679098590242591856729793986505385251221012864455388836585510993681703579733348817501771946106552093704 : Int) * 5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 + (49986423887295596991239542862425967992321501599779353338813134081806607866755482084053216333326977809211 : Int) * 125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205) * (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) = (-67734040665592721829267123686288278964915874605373903643063479292999633443943803223753635983803712093730643385553122551987697700029647 : Int) * 125454367350196111277184788614350815398372732254313252702942161415356145312953815565064510830535132568123934153197205 * 5284116295927164888907569736817880270622454247608612406883951183763275102211748272726863226178133802281568580400266378250848219168768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) = N3.frac (-67734040665592721829267123686288278964915874605373903643063479292999633443943803223753635983803712093730643385553122551987697700029647) (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087376489088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67734040665592721829267123686288278964915874605373903643063479292999633443943803223753635983803712093730643385553122551987697700029647 : Int) * 1087376489088 + (1 : Int) * 6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040) * (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) = (-67734040659979988444793556216268638776923063059468235969621398300306714837084347845506132619112380488028703879728989330499786769679567 : Int) * 6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 * 1087376489088 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogUp - q11EdgeS000G005082P06LogDown) / q11EdgeS000G005082P06LogDown)) = N3.frac (-67734040659979988444793556216268638776923063059468235969621398300306714837084347845506132619112380488028703879728989330499786769679567) (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-67734040659979988444793556216268638776923063059468235969621398300306714837084347845506132619112380488028703879728989330499786769679567 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040) * (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 : Int) = (396981255532748818226070200798260318952700134982389763391133606474384378392625161422247590913715349950412584594575362501366006146241199474257072294497 : Int) * 6103154321795875446688243046024651712568934655987947329950963617246582743054569254999527026235744541635211710362307666879729693139927040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogUp - q11EdgeS000G005082P06LogDown) / q11EdgeS000G005082P06LogDown)) + ((q11EdgeS000G005082P06LogK : Rat) * L2.hi)) = N3.frac (396981255532748818226070200798260318952700134982389763391133606474384378392625161422247590913715349950412584594575362501366006146241199474257072294497) (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749920782429 : Int) * 582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 ≤ (396981255532213546258127321893222996449196918845295870015907108661069603437609909765891501718776769911111033715457129059716717837144882405500994557343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291118916466784594149549633297646021263889738527805310675767232941742886493114202051838532709285019520331985342664068530752719204501022531118503559168 rfl
  have hInt115 : (396981255532213546258127321893222996449196918845295870015907108661069603437609909765891501718776769911111033715457129059716717837144882405500994557343 : Int) * 1099511627776 < ((749920782429 : Int)+1) * 582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290923236109268590997568271939995476593102473385107757137244281459367070539525230378383694981959538969964541600762794842024236699498977468881496440831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogK : Rat) * L2.lo))) = N3.frac (749920782429) 1099511627776 := root129_rdn_cert (749920782429 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749920782431 : Int)-1) * 582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 < (396981255532748818226070200798260318952700134982389763391133606474384378392625161422247590913715349950412584594575362501366006146241199474257072294497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297614516666469084067670719919501160754155005759561606268188495600569453046838577037979824372550722250608117388604908004393971135108966802507717148671 rfl
  have hInt119 : (396981255532748818226070200798260318952700134982389763391133606474384378392625161422247590913715349950412584594575362501366006146241199474257072294497 : Int) * 1099511627776 ≤ (749920782431 : Int) * 582042152576053185147117905237641497856992211912913067813011514401109957032639432430222227691244558490296526943426863372776955904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284427635909584101079447185318140337102837206153351461544823018800540503985800855392242403318693836239688409554821955368382984768891033197492282851328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogUp - q11EdgeS000G005082P06LogDown) / q11EdgeS000G005082P06LogDown)) + ((q11EdgeS000G005082P06LogK : Rat) * L2.hi))) = N3.frac (749920782431) 1099511627776 := root129_rup_cert (749920782431 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082P06LogPositive.lo = N3.frac (749920782429) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G005082P06LogPositive.hi = N3.frac (749920782431) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749920782429 : Int) * 1099511627776 = (749920782429 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogK : Rat) * L2.lo))) = q11EdgeS000G005082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749920782431 : Int) * 1099511627776 = (749920782431 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082P06LogY * q11EdgeS000G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P06LogY) * q11EdgeS000G005082P06LogP6) / ((1 : Rat) - (q11EdgeS000G005082P06LogY ^ 2))))) + ((q11EdgeS000G005082P06LogUp - q11EdgeS000G005082P06LogDown) / q11EdgeS000G005082P06LogDown)) + ((q11EdgeS000G005082P06LogK : Rat) * L2.hi))) = q11EdgeS000G005082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082P06LogValue : QI := ⟨((749920782429 : Rat) / 1099511627776), ((749920782431 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P06LogValue_exact : logI q11EdgeS000G005082P06LogArgument = q11EdgeS000G005082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P06LogArgument q11EdgeS000G005082P06LogK q11EdgeS000G005082P06LogPositive q11EdgeS000G005082P06LogValue q11EdgeS000G005082P06LogK_exact q11EdgeS000G005082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06LogArgument = N3.frac (12072733815562690148139342855588522267361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (12072733815562690148139342855588522267361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12072733815562690148139342855588522267360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P06LogPositive.lo = N3.frac (749920782429) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082P06LogPositive.hi = N3.frac (749920782431) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082P06LogValue.lo = N3.frac (749920782429) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082P06LogValue.hi = N3.frac (749920782431) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749920782429 : Int) * 1099511627776 = (749920782429 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082P06LogPositive.lo = q11EdgeS000G005082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749920782431 : Int) * 1099511627776 = (749920782431 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082P06LogPositive.hi = q11EdgeS000G005082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P06AtanMagnitude : Rat := ((109873400906951702769 : Rat) / 754711006250000000)
def q11EdgeS000G005082P06AtanReduced : Rat := ((754711006250000000 : Rat) / 109873400906951702769)
def q11EdgeS000G005082P06AtanRatio : Rat := ((754711006250000000 : Rat) / 109873400906951702769)
def q11EdgeS000G005082P06AtanDown : Rat := ((3776225729 : Rat) / 549755813888)
def q11EdgeS000G005082P06AtanUp : Rat := ((7552451459 : Rat) / 1099511627776)
def q11EdgeS000G005082P06AtanIndex : Nat := 0
theorem q11EdgeS000G005082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P06AtanArgument = q11EdgeS000G005082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P06AtanArgument = N3.frac (109873400906951702769) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (109873400906951702769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109873400906951702769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P06AtanMagnitude = N3.frac (109873400906951702769) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109873400906951702769 : Int) * 754711006250000000 = (109873400906951702769 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082P06AtanArgument = q11EdgeS000G005082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P06AtanMagnitude = q11EdgeS000G005082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P06AtanMagnitude = N3.frac (109873400906951702769) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (109873400906951702769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109118689900701702768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (109873400906951702769 : Int) = (754711006250000000 : Int) * 1 * (109873400906951702769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P06AtanMagnitude) = N3.frac (754711006250000000) (109873400906951702769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P06AtanReduced = N3.frac (754711006250000000) (109873400906951702769) := rfl
  have hInt14 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 109873400906951702769 = (754711006250000000 : Int) * 109873400906951702769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P06AtanMagnitude) = q11EdgeS000G005082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P06AtanIndex_exact : atIdx q11EdgeS000G005082P06AtanReduced = q11EdgeS000G005082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P06AtanReduced = N3.frac (754711006250000000) (109873400906951702769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109873400906951702769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109873400906951702768 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 109873400906951702769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103835712856951702768 rfl
  have hBridge13 : q11EdgeS000G005082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P06AtanIndex]
theorem q11EdgeS000G005082P06AtanRatio_exact : (q11EdgeS000G005082P06AtanReduced - (q11EdgeS000G005082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P06AtanReduced * ((q11EdgeS000G005082P06AtanIndex : Rat) / 4)) = q11EdgeS000G005082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P06AtanReduced = N3.frac (754711006250000000) (109873400906951702769) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 109873400906951702769) * (109873400906951702769 : Int) = (754711006250000000 : Int) * 109873400906951702769 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P06AtanReduced - ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (109873400906951702769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109873400906951702769 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P06AtanReduced * ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P06AtanReduced * ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (109873400906951702769 : Int) = (754711006250000000 : Int) * 109873400906951702769 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P06AtanReduced - ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P06AtanReduced * ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (109873400906951702769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P06AtanRatio = N3.frac (754711006250000000) (109873400906951702769) := rfl
  have hInt35 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109873400906951702769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 109873400906951702769 = (754711006250000000 : Int) * 109873400906951702769 := rfl
  have hBridge38 : ((q11EdgeS000G005082P06AtanReduced - ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P06AtanReduced * ((q11EdgeS000G005082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P06AtanDown_exact : rdn q11EdgeS000G005082P06AtanRatio = q11EdgeS000G005082P06AtanDown := by
  have hBridge1 : q11EdgeS000G005082P06AtanRatio = N3.frac (754711006250000000) (109873400906951702769) := rfl
  have hInt2 : 0 < (109873400906951702769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7552451458 : Int) * 109873400906951702769 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107274499686683312798 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((7552451458 : Int)+1) * 109873400906951702769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2598901220268389970 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P06AtanRatio) = N3.frac (7552451458) 1099511627776 := root129_rdn_cert (7552451458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7552451458 : Int) * 549755813888 = (3776225729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P06AtanRatio) = q11EdgeS000G005082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P06AtanUp_exact : rup q11EdgeS000G005082P06AtanRatio = q11EdgeS000G005082P06AtanUp := by
  have hBridge1 : q11EdgeS000G005082P06AtanRatio = N3.frac (754711006250000000) (109873400906951702769) := rfl
  have hInt2 : 0 < (109873400906951702769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7552451459 : Int)-1) * 109873400906951702769 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107274499686683312797 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (7552451459 : Int) * 109873400906951702769 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2598901220268389971 rfl
  have hBridge5 : (rup q11EdgeS000G005082P06AtanRatio) = N3.frac (7552451459) 1099511627776 := root129_rup_cert (7552451459 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P06AtanUp = N3.frac (7552451459) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7552451459 : Int) * 1099511627776 = (7552451459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P06AtanRatio) = q11EdgeS000G005082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P06AtanH0 : Rat := ((8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G005082P06AtanH1 : Rat := ((9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G005082P06AtanH2 : Rat := ((19130996133504641048961094516717189225839913688689640530792359158151086917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G005082P06AtanH3 : Rat := ((9042709540388549772497730374318827115590556375359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G005082P06AtanH4 : Rat := ((3324417665013422976209015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G005082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P06AtanP1 : Rat := ((14259880756361581441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G005082P06AtanP2 : Rat := ((203344199185651348000616039930475636481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G005082P06AtanP3 : Rat := ((2899664032885226017239982584883172323188038380090192149121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G005082P06AtanP4 : Rat := ((41348863342453850339377463306875009265517883330907193203029147602722058063361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G005082P06AtanP5 : Rat := ((589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G005082P06AtanP6 : Rat := ((8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G005082P06AtanH6_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 6 0 = q11EdgeS000G005082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P06AtanH5_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 5 1 = q11EdgeS000G005082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14259880756361581441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH6)) = q11EdgeS000G005082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P06AtanDown ^ 2) 5 0 q11EdgeS000G005082P06AtanH6 q11EdgeS000G005082P06AtanH5 q11EdgeS000G005082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ebde48e62e206cb : q11EdgeS000G005082P06AtanH4 = N3.frac (3324417665013422976209015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanH4_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 4 2 = q11EdgeS000G005082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH4 = N3.frac (3324417665013422976209015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9ebde48e62e206cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14259880756361581441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-14259880756361581441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH5) = N3.frac (-14259880756361581441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-14259880756361581441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324417665013422976209015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH5)) = N3.frac (3324417665013422976209015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324417665013422976209015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324417665013422976209015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH5)) = q11EdgeS000G005082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P06AtanDown ^ 2) 4 1 q11EdgeS000G005082P06AtanH5 q11EdgeS000G005082P06AtanH4 q11EdgeS000G005082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da8d93df563c74b0 : q11EdgeS000G005082P06AtanH3 = N3.frac (9042709540388549772497730374318827115590556375359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanH3_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 3 3 = q11EdgeS000G005082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH3 = N3.frac (9042709540388549772497730374318827115590556375359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da8d93df563c74b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P06AtanH4 = N3.frac (3324417665013422976209015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9ebde48e62e206cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14259880756361581441 : Int) * (3324417665013422976209015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-47405799487433412509932587596295504360890615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH4) = N3.frac (-47405799487433412509932587596295504360890615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-47405799487433412509932587596295504360890615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042709540388549772497730374318827115590556375359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH4)) = N3.frac (9042709540388549772497730374318827115590556375359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042709540388549772497730374318827115590556375359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042709540388549772497730374318827115590556375359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH4)) = q11EdgeS000G005082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P06AtanDown ^ 2) 3 2 q11EdgeS000G005082P06AtanH4 q11EdgeS000G005082P06AtanH3 q11EdgeS000G005082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88433e46828dcb38 : q11EdgeS000G005082P06AtanH2 = N3.frac (19130996133504641048961094516717189225839913688689640530792359158151086917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanH2_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 2 4 = q11EdgeS000G005082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH2 = N3.frac (19130996133504641048961094516717189225839913688689640530792359158151086917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88433e46828dcb38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P06AtanH3 = N3.frac (9042709540388549772497730374318827115590556375359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da8d93df563c74b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14259880756361581441 : Int) * (9042709540388549772497730374318827115590556375359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-128947959760353961609746702945065670912076433334200023631598044112319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH3) = N3.frac (-128947959760353961609746702945065670912076433334200023631598044112319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-128947959760353961609746702945065670912076433334200023631598044112319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130996133504641048961094516717189225839913688689640530792359158151086917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH3)) = N3.frac (19130996133504641048961094516717189225839913688689640530792359158151086917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130996133504641048961094516717189225839913688689640530792359158151086917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130996133504641048961094516717189225839913688689640530792359158151086917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH3)) = q11EdgeS000G005082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P06AtanDown ^ 2) 2 3 q11EdgeS000G005082P06AtanH3 q11EdgeS000G005082P06AtanH2 q11EdgeS000G005082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14c154facf073e1c : q11EdgeS000G005082P06AtanH1 = N3.frac (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanH1_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 1 5 = q11EdgeS000G005082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH1 = N3.frac (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14c154facf073e1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P06AtanH2 = N3.frac (19130996133504641048961094516717189225839913688689640530792359158151086917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88433e46828dcb38
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14259880756361581441 : Int) * (19130996133504641048961094516717189225839913688689640530792359158151086917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-272805723614190650880486001982303671044256923015795250288475613416054950964405486155165107397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH2) = N3.frac (-272805723614190650880486001982303671044256923015795250288475613416054950964405486155165107397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-272805723614190650880486001982303671044256923015795250288475613416054950964405486155165107397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH2)) = N3.frac (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH2)) = q11EdgeS000G005082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P06AtanDown ^ 2) 1 4 q11EdgeS000G005082P06AtanH2 q11EdgeS000G005082P06AtanH1 q11EdgeS000G005082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f60655bdba348b18 : q11EdgeS000G005082P06AtanH0 = N3.frac (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanH0_exact : hsum (-q11EdgeS000G005082P06AtanDown ^ 2) 0 6 = q11EdgeS000G005082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge8 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (-14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P06AtanH0 = N3.frac (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f60655bdba348b18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P06AtanH1 = N3.frac (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14c154facf073e1c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14259880756361581441 : Int) * (9636699953997679345154783852380176650884126537303288694159215653428239348473409951062755813063483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-137418192228842044818482498706172628933210241948421318982737832276448413191654295912572610087320105366351768807619003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH1) = N3.frac (-137418192228842044818482498706172628933210241948421318982737832276448413191654295912572610087320105366351768807619003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-137418192228842044818482498706172628933210241948421318982737832276448413191654295912572610087320105366351768807619003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH1)) = N3.frac (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P06AtanDown ^ 2)) * q11EdgeS000G005082P06AtanH1)) = q11EdgeS000G005082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P06AtanDown ^ 2) 0 5 q11EdgeS000G005082P06AtanH1 q11EdgeS000G005082P06AtanH0 q11EdgeS000G005082P06AtanH1_exact hBridge33
theorem q11EdgeS000G005082P06AtanP0_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2ef0f7aa52c0b11e : q11EdgeS000G005082P06AtanP1 = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanP1_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP1 = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ef0f7aa52c0b11e
  have hBridge2 : q11EdgeS000G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge10 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14259880756361581441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06AtanP0 * (q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14259880756361581441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (14259880756361581441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P06AtanP0 * (q11EdgeS000G005082P06AtanDown ^ 2)) = q11EdgeS000G005082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06AtanDown ^ 2) 0 q11EdgeS000G005082P06AtanP0 q11EdgeS000G005082P06AtanP1 q11EdgeS000G005082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23ae8c05886122c7 : q11EdgeS000G005082P06AtanP2 = N3.frac (203344199185651348000616039930475636481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanP2_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP2 = N3.frac (203344199185651348000616039930475636481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23ae8c05886122c7
  have hBridge2 : q11EdgeS000G005082P06AtanP1 = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ef0f7aa52c0b11e
  have hBridge3 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge10 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14259880756361581441 : Int) * (14259880756361581441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (203344199185651348000616039930475636481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06AtanP1 * (q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (203344199185651348000616039930475636481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203344199185651348000616039930475636481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (203344199185651348000616039930475636481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P06AtanP1 * (q11EdgeS000G005082P06AtanDown ^ 2)) = q11EdgeS000G005082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06AtanDown ^ 2) 1 q11EdgeS000G005082P06AtanP1 q11EdgeS000G005082P06AtanP2 q11EdgeS000G005082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_adbc4c5cc2df6460 : q11EdgeS000G005082P06AtanP3 = N3.frac (2899664032885226017239982584883172323188038380090192149121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanP3_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP3 = N3.frac (2899664032885226017239982584883172323188038380090192149121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adbc4c5cc2df6460
  have hBridge2 : q11EdgeS000G005082P06AtanP2 = N3.frac (203344199185651348000616039930475636481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23ae8c05886122c7
  have hBridge3 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge10 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203344199185651348000616039930475636481 : Int) * (14259880756361581441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2899664032885226017239982584883172323188038380090192149121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06AtanP2 * (q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (2899664032885226017239982584883172323188038380090192149121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2899664032885226017239982584883172323188038380090192149121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2899664032885226017239982584883172323188038380090192149121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P06AtanP2 * (q11EdgeS000G005082P06AtanDown ^ 2)) = q11EdgeS000G005082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06AtanDown ^ 2) 2 q11EdgeS000G005082P06AtanP2 q11EdgeS000G005082P06AtanP3 q11EdgeS000G005082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72ca64a83638042c : q11EdgeS000G005082P06AtanP4 = N3.frac (41348863342453850339377463306875009265517883330907193203029147602722058063361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanP4_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP4 = N3.frac (41348863342453850339377463306875009265517883330907193203029147602722058063361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_72ca64a83638042c
  have hBridge2 : q11EdgeS000G005082P06AtanP3 = N3.frac (2899664032885226017239982584883172323188038380090192149121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adbc4c5cc2df6460
  have hBridge3 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge10 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2899664032885226017239982584883172323188038380090192149121 : Int) * (14259880756361581441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (41348863342453850339377463306875009265517883330907193203029147602722058063361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06AtanP3 * (q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (41348863342453850339377463306875009265517883330907193203029147602722058063361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41348863342453850339377463306875009265517883330907193203029147602722058063361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (41348863342453850339377463306875009265517883330907193203029147602722058063361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P06AtanP3 * (q11EdgeS000G005082P06AtanDown ^ 2)) = q11EdgeS000G005082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06AtanDown ^ 2) 3 q11EdgeS000G005082P06AtanP3 q11EdgeS000G005082P06AtanP4 q11EdgeS000G005082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_184be0d558b1a9ec : q11EdgeS000G005082P06AtanP5 = N3.frac (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanP5_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP5 = N3.frac (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_184be0d558b1a9ec
  have hBridge2 : q11EdgeS000G005082P06AtanP4 = N3.frac (41348863342453850339377463306875009265517883330907193203029147602722058063361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_72ca64a83638042c
  have hBridge3 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge10 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41348863342453850339377463306875009265517883330907193203029147602722058063361 : Int) * (14259880756361581441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06AtanP4 * (q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P06AtanP4 * (q11EdgeS000G005082P06AtanDown ^ 2)) = q11EdgeS000G005082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06AtanDown ^ 2) 4 q11EdgeS000G005082P06AtanP4 q11EdgeS000G005082P06AtanP5 q11EdgeS000G005082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10c1eec7d0c9420a : q11EdgeS000G005082P06AtanP6 = N3.frac (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanP6_exact : (q11EdgeS000G005082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P06AtanP6 = N3.frac (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_10c1eec7d0c9420a
  have hBridge2 : q11EdgeS000G005082P06AtanP5 = N3.frac (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_184be0d558b1a9ec
  have hBridge3 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776225729 : Int) * (3776225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14259880756361581441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P06AtanDown ^ 2) = (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanDown) := pow_two q11EdgeS000G005082P06AtanDown
  have hBridge10 : (q11EdgeS000G005082P06AtanDown ^ 2) = N3.frac (14259880756361581441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589629860674482479863669297711513509348104649941370972243908645562756493749630089857951739683201 : Int) * (14259880756361581441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P06AtanP5 * (q11EdgeS000G005082P06AtanDown ^ 2)) = N3.frac (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P06AtanP5 * (q11EdgeS000G005082P06AtanDown ^ 2)) = q11EdgeS000G005082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P06AtanDown ^ 2) 5 q11EdgeS000G005082P06AtanP5 q11EdgeS000G005082P06AtanP6 q11EdgeS000G005082P06AtanP5_exact hBridge19
def q11EdgeS000G005082P06AtanSeries : QI := ⟨((129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Rat) / (45045 * 2 ^ 507)), ((129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G005082P06AtanShifted : QI := ⟨((129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Rat) / (45045 * 2 ^ 507)), ((129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G005082P06AtanPositive : QI := ⟨((562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971 : Rat) / (859165191650390625 * 2 ^ 507)), ((562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G005082P06AtanValue : QI := ⟨((214944561687 : Rat) / 137438953472), ((859778246749 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_53b5c5ec89c31413 : q11EdgeS000G005082P06AtanSeries.lo = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76842493760416d4 : q11EdgeS000G005082P06AtanSeries.hi = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanSeries_exact : atser q11EdgeS000G005082P06AtanRatio = q11EdgeS000G005082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P06AtanRatio q11EdgeS000G005082P06AtanDown q11EdgeS000G005082P06AtanUp q11EdgeS000G005082P06AtanH0 q11EdgeS000G005082P06AtanP6 q11EdgeS000G005082P06AtanSeries
    q11EdgeS000G005082P06AtanDown_exact q11EdgeS000G005082P06AtanUp_exact q11EdgeS000G005082P06AtanH0_exact q11EdgeS000G005082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06AtanDown = N3.frac (3776225729) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082P06AtanUp = N3.frac (7552451459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P06AtanH0 = N3.frac (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f60655bdba348b18
  have hBridge7 : q11EdgeS000G005082P06AtanP6 = N3.frac (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_10c1eec7d0c9420a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3776225729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3776225729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3776225729 : Int) * (8737651475920210868070181450109141624785549770376469031765230807493254811634029770891315112073191572399911471361631897157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (32995344314404724231112043769600670461620057150305664373923582862879474813645471752791759388857304546842511975478041033471345352453 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanH0) = N3.frac (32995344314404724231112043769600670461620057150305664373923582862879474813645471752791759388857304546842511975478041033471345352453) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3776225729 : Int) * (8408051503608213109546403928982805359801050659774127105302524514741899607069324149426055527392997151723064701072641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) = N3.frac (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) / (13 : Rat)) = N3.frac (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((32995344314404724231112043769600670461620057150305664373923582862879474813645471752791759388857304546842511975478041033471345352453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanH0) - ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) / (13 : Rat))) = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((32995344314404724231112043769600670461620057150305664373923582862879474813645471752791759388857304546842511975478041033471345352453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (31750700418682470679984226036051558398279829822671484103559685401221601090550172139703711465524100138760353606922200842180289 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (129639001923465534446943636416447841015336628096558694625666943146263073231448508924220888270358747757343017310436029267525864553945693438381833796321213001 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanH0) + ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) / (13 : Rat))) = N3.frac (129639001923465534446943636416447841015336628096558694625666943146263073231448508924220888270358747757343017310436029267525864553945693438381833796321213001) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7552451459 : Int) * 549755813888 - (3776225729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G005082P06AtanUp - q11EdgeS000G005082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((129639001923465534446943636416447841015336628096558694625666943146263073231448508924220888270358747757343017310436029267525864553945693438381833796321213001 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanH0) + ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P06AtanUp - q11EdgeS000G005082P06AtanDown)) = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P06AtanSeries.lo = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53b5c5ec89c31413
  have hBridge52 : q11EdgeS000G005082P06AtanSeries.hi = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76842493760416d4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanH0) - ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) / (13 : Rat))) = q11EdgeS000G005082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanH0) + ((q11EdgeS000G005082P06AtanDown * q11EdgeS000G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P06AtanUp - q11EdgeS000G005082P06AtanDown)) = q11EdgeS000G005082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99fb811b9f573dcb : q11EdgeS000G005082P06AtanShifted.lo = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05f3ecad4a2191c8 : q11EdgeS000G005082P06AtanShifted.hi = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanShifted_exact : atanS q11EdgeS000G005082P06AtanReduced = q11EdgeS000G005082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P06AtanReduced q11EdgeS000G005082P06AtanRatio q11EdgeS000G005082P06AtanIndex q11EdgeS000G005082P06AtanSeries q11EdgeS000G005082P06AtanShifted
    q11EdgeS000G005082P06AtanIndex_exact q11EdgeS000G005082P06AtanRatio_exact q11EdgeS000G005082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06AtanSeries.lo = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53b5c5ec89c31413
  have hBridge5 : q11EdgeS000G005082P06AtanSeries.hi = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76842493760416d4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P06AtanSeries.lo) = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P06AtanSeries.hi) = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P06AtanShifted.lo = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99fb811b9f573dcb
  have hBridge17 : q11EdgeS000G005082P06AtanShifted.hi = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f3ecad4a2191c8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P06AtanSeries.lo) = q11EdgeS000G005082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P06AtanSeries.hi) = q11EdgeS000G005082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_154733faf28455b7 : q11EdgeS000G005082P06AtanPositive.lo = N3.frac (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0786f8d4c19cfa06 : q11EdgeS000G005082P06AtanPositive.hi = N3.frac (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P06AtanPositive_exact : atanP q11EdgeS000G005082P06AtanMagnitude = q11EdgeS000G005082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P06AtanMagnitude q11EdgeS000G005082P06AtanReduced q11EdgeS000G005082P06AtanShifted q11EdgeS000G005082P06AtanPositive
    q11EdgeS000G005082P06AtanReduced_exact q11EdgeS000G005082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06AtanMagnitude = N3.frac (109873400906951702769) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (109873400906951702769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109118689900701702768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P06AtanShifted.lo = N3.frac (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99fb811b9f573dcb
  have hBridge24 : q11EdgeS000G005082P06AtanShifted.hi = N3.frac (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f3ecad4a2191c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (129639001940630959672649675242446870216512552930841605189185452117265359028119025278607648812145758061602660357420209457023394012969796717736514071177394761 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P06AtanShifted.hi) = N3.frac (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (129639001923465534446943636196415487113867106284268008195829643446183852560335124086552268439893052199830324382289308811443850592336442942410981960011810231 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P06AtanShifted.lo) = N3.frac (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P06AtanPositive.lo = N3.frac (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_154733faf28455b7
  have hBridge46 : q11EdgeS000G005082P06AtanPositive.hi = N3.frac (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0786f8d4c19cfa06
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P06AtanShifted.hi) = q11EdgeS000G005082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P06AtanShifted.lo) = q11EdgeS000G005082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P06AtanValue_exact : atanI q11EdgeS000G005082P06AtanArgument = q11EdgeS000G005082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P06AtanArgument q11EdgeS000G005082P06AtanMagnitude q11EdgeS000G005082P06AtanPositive q11EdgeS000G005082P06AtanValue
    q11EdgeS000G005082P06AtanMagnitude_exact q11EdgeS000G005082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06AtanArgument = N3.frac (109873400906951702769) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (109873400906951702769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109873400906951702769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P06AtanPositive.lo = N3.frac (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_154733faf28455b7
  have hBridge10 : q11EdgeS000G005082P06AtanPositive.hi = N3.frac (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0786f8d4c19cfa06
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719556493496 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124667846948595405183094867598243217510964346460909693044505482756722113506670674334778531504132980384332537892619473809021175604715950159763095581584465742201263275114496 rfl
  have hInt13 : (562990539750839330877165797585015547841132382371941077974456327934716884581151944924553069386362267529322503603359828021775627170095201213900686532238955187657560296194971 : Int) * 1099511627776 < ((1719556493496 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 235317211480803302177120293274801713669696398080129988211048373873869553629678362102518590831854208968357136635031755191491986800336314317988817321890734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P06AtanPositive.lo) = N3.frac (1719556493496) 1099511627776 := root129_rdn_cert (1719556493496 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719556493498 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124667848927634197641240991602691541153431410558142184258424090508900967619216761737129943156730044067829459617047350263616038167784412538424773772134207210190240871350271 rfl
  have hInt17 : (562990539751166735382324679005207268381081450246439008261489007280573509426100519207859671909442021169871040911342767292009754700384087428165290233957773954237298864618597 : Int) * 1099511627776 ≤ (1719556493498 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 235317209501764509718974169270353390027229333982897496997129766121690699517132274700167179179257145284860214910603878736897124237267851939327139131340992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G005082P06AtanPositive.hi) = N3.frac (1719556493498) 1099511627776 := root129_rup_cert (1719556493498 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P06AtanValue.lo = N3.frac (214944561687) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G005082P06AtanValue.hi = N3.frac (859778246749) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719556493496 : Int) * 137438953472 = (214944561687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P06AtanPositive.lo) = q11EdgeS000G005082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719556493498 : Int) * 549755813888 = (859778246749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P06AtanPositive.hi) = q11EdgeS000G005082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P06 : EV := ⟨⟨((-1002364758007 : Rat) / 1099511627776), ((-1002364758005 : Rat) / 1099511627776)⟩, ⟨((749920782429 : Rat) / 2199023255552), ((749920782431 : Rat) / 2199023255552)⟩, ⟨((214944561687 : Rat) / 137438953472), ((859778246749 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G005082P06AtU_exact : edge q11EdgeS000G005082P06U q11EdgeS000G005082Y = q11EdgeS000G005082P06 := by
  refine q11Edge082_exact q11EdgeS000G005082P06U q11EdgeS000G005082Y q11EdgeS000G005082P06LogArgument q11EdgeS000G005082P06AtanArgument q11EdgeS000G005082P06LogValue q11EdgeS000G005082P06AtanValue q11EdgeS000G005082P06
    q11EdgeS000G005082P06LogArgument_exact q11EdgeS000G005082P06AtanArgument_exact q11EdgeS000G005082P06LogValue_exact q11EdgeS000G005082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P06U = N3.frac (109873400906951702769) (78126390273907405000) := rfl
  have hBridge5 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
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
  have hInt17 : 0 < (78126390273907405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78126390273907404999 rfl
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (109873400906951702769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109873400906951702769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P06LogValue.lo = N3.frac (749920782429) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082P06LogValue.hi = N3.frac (749920782431) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749920782429 : Int) * (2199023255552 : Int) = (749920782429 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) = N3.frac (749920782429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749920782431 : Int) * (2199023255552 : Int) = (749920782431 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) = N3.frac (749920782431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P06AtanValue.lo = N3.frac (214944561687) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G005082P06AtanValue.hi = N3.frac (859778246749) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749920782429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449102473123 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449102473123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109873400906951702769 : Int) * (-1449102473123 : Int) * (171801749084653970742900162560000 : Int) = (-159217816984698583685673907177587 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) - (1 : Rat))) = N3.frac (-159217816984698583685673907177587) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134220116472385914642890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (214944561687 : Int) * (134220116472385914642890752 : Int) = (2027762830484512094296875 : Int) * 15625278054781481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.lo) = N3.frac (2027762830484512094296875) (134220116472385914642890752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134220116472385914642890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-159217816984698583685673907177587 : Int) * 134220116472385914642890752 + (2027762830484512094296875 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (-156622280561678408204973907177587 : Int) * 171801749084653970742900162560000 * 134220116472385914642890752 := rfl
  have hBridge57 : ((q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.lo)) = N3.frac (-156622280561678408204973907177587) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749920782431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449102473121 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449102473121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109873400906951702769 : Int) * (-1449102473121 : Int) * (171801749084653970742900162560000 : Int) = (-159217816984478836883860003772049 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159217816984478836883860003772049) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (859778246749 : Int) * (536880465889543658571563008 : Int) = (8111051321947482264765625 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.hi) = N3.frac (8111051321947482264765625) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159217816984478836883860003772049 : Int) * 536880465889543658571563008 + (8111051321947482264765625 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (-156622280561455642559135003772049 : Int) * 171801749084653970742900162560000 * 536880465889543658571563008 := rfl
  have hBridge77 : ((q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.hi)) = N3.frac (-156622280561455642559135003772049) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1002364758007 : Int) * 171801749084653970742900162560000 ≤ (-156622280561678408204973907177587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58120968955324517379949344063488 rfl
  have hInt80 : (-156622280561678408204973907177587 : Int) * 1099511627776 < ((-1002364758007 : Int)+1) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113680780129329453362950818496511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.lo))) = N3.frac (-1002364758007) 1099511627776 := root129_rdn_cert (-1002364758007 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1002364758005 : Int)-1) * 171801749084653970742900162560000 < (-156622280561455642559135003772049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131252637739575151126965414526975 rfl
  have hInt84 : (-156622280561455642559135003772049 : Int) * 1099511627776 ≤ (-1002364758005 : Int) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40549111345078819615934748033024 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.hi))) = N3.frac (-1002364758005) 1099511627776 := root129_rup_cert (-1002364758005 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P06.g.lo = N3.frac (-1002364758007) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1002364758007 : Int) * 1099511627776 = (-1002364758007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.lo))) = q11EdgeS000G005082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P06.g.hi = N3.frac (-1002364758005) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1002364758005 : Int) * 1099511627776 = (-1002364758005 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P06AtanValue.hi))) = q11EdgeS000G005082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P06.l.lo = N3.frac (749920782429) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749920782429 : Int) * 2199023255552 = (749920782429 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.lo) = q11EdgeS000G005082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P06.l.hi = N3.frac (749920782431) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749920782431 : Int) * 2199023255552 = (749920782431 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P06LogValue.hi) = q11EdgeS000G005082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P06.a.lo = N3.frac (214944561687) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214944561687 : Int) * 137438953472 = (214944561687 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G005082P06AtanValue.lo = q11EdgeS000G005082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P06.a.hi = N3.frac (859778246749) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859778246749 : Int) * 549755813888 = (859778246749 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G005082P06AtanValue.hi = q11EdgeS000G005082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P06_exact : edge (q11EdgeS000G005082X - pinnedEdge 6) q11EdgeS000G005082Y = q11EdgeS000G005082P06 := by
  rw [q11EdgeS000G005082P06U_exact]
  exact q11EdgeS000G005082P06AtU_exact

end Li2Lean.P0.Q11Data
end
