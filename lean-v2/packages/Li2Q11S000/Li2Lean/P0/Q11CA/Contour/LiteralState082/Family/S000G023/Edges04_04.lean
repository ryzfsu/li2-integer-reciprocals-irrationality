/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082P04U : Rat := ((2070134355837015588731 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082P04LogArgument : Rat := ((4288118818639400650711408002788702534190361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082P04AtanArgument : Rat := ((2070134355837015588731 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082P04U_exact : q11EdgeS000G023082X - pinnedEdge 4 = q11EdgeS000G023082P04U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (24 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (2070134355837015588731 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 4) = N3.frac (2070134355837015588731) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P04U = N3.frac (2070134355837015588731) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070134355837015588731 : Int) * 1250406181029753845000 = (2070134355837015588731 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 4) = q11EdgeS000G023082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P04LogArgument_exact : q11EdgeS000G023082P04U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P04LogArgument := by
  have hBridge1 : q11EdgeS000G023082P04U = N3.frac (2070134355837015588731) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070134355837015588731 : Int) * (2070134355837015588731 : Int) * (1563515617557413544393917181292284025000000 : Int) = (4285456251216735477505783002788702534190361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082P04U * q11EdgeS000G023082P04U) = N3.frac (4285456251216735477505783002788702534190361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04U ^ 2) = (q11EdgeS000G023082P04U * q11EdgeS000G023082P04U) := pow_two q11EdgeS000G023082P04U
  have hBridge8 : (q11EdgeS000G023082P04U ^ 2) = N3.frac (4285456251216735477505783002788702534190361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4285456251216735477505783002788702534190361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (4288118818639400650711408002788702534190361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P04U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (4288118818639400650711408002788702534190361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P04LogArgument = N3.frac (4288118818639400650711408002788702534190361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4288118818639400650711408002788702534190361 : Int) * 1563515617557413544393917181292284025000000 = (4288118818639400650711408002788702534190361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P04U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P04AtanArgument_exact : q11EdgeS000G023082P04U / q11EdgeS000G023082Y = q11EdgeS000G023082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P04U = N3.frac (2070134355837015588731) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070134355837015588731 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (2070134355837015588731 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P04U / q11EdgeS000G023082Y) = N3.frac (2070134355837015588731) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P04AtanArgument = N3.frac (2070134355837015588731) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2070134355837015588731 : Int) * 51600071925000000000 = (2070134355837015588731 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P04U / q11EdgeS000G023082Y) = q11EdgeS000G023082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P04LogK : Int := 2
def q11EdgeS000G023082P04LogDown : Rat := ((23558869359 : Rat) / 34359738368)
def q11EdgeS000G023082P04LogUp : Rat := ((753883819489 : Rat) / 1099511627776)
def q11EdgeS000G023082P04LogY : Rat := ((-10800869009 : Rat) / 57918607727)
theorem q11EdgeS000G023082P04LogK_exact : logRed q11EdgeS000G023082P04LogArgument = q11EdgeS000G023082P04LogK := by
  have hBridge1 : q11EdgeS000G023082P04LogArgument = N3.frac (4288118818639400650711408002788702534190361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (331079637140776021479421637939096528643241 : Int) * 4288118818639400650711408002788702534190361 + (-908023435486747265848883406273194054091270 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P04LogArgument.num = (4288118818639400650711408002788702534190361 : Int) ∧ q11EdgeS000G023082P04LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (331079637140776021479421637939096528643241) (-908023435486747265848883406273194054091270) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4288118818639400650711408002788702534190361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4288118818639400650711408002788702534190361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4288118818639400650711408002788702534190361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127031235114827088787834362584568050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4288118818639400650711408002788702534190361 : Int) * 1 * (3127031235114827088787834362584568050000000 : Int) = (4288118818639400650711408002788702534190361 : Int) * 1563515617557413544393917181292284025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P04LogArgument / pow2z (1 : Int)) = N3.frac (4288118818639400650711408002788702534190361) (3127031235114827088787834362584568050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3127031235114827088787834362584568050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127031235114827088787834362584568049999999 rfl
  have hInt41 : (4 : Int) * 3127031235114827088787834362584568050000000 < (4288118818639400650711408002788702534190361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356231515458893596982886558027835402571082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4288118818639400650711408002788702534190361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G023082P04LogDown_exact : rdn (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK) = q11EdgeS000G023082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogArgument = N3.frac (4288118818639400650711408002788702534190361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4288118818639400650711408002788702534190361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (4288118818639400650711408002788702534190361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK) = N3.frac (4288118818639400650711408002788702534190361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254062470229654177575668725169136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753883819488 : Int) * 6254062470229654177575668725169136100000000 ≤ (4288118818639400650711408002788702534190361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5817555120613286892783388869395800559067136 rfl
  have hInt18 : (4288118818639400650711408002788702534190361 : Int) * 1099511627776 < ((753883819488 : Int)+1) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436507349616367284792279855773335540932863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK)) = N3.frac (753883819488) 1099511627776 := root129_rdn_cert (753883819488 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P04LogDown = N3.frac (23558869359) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753883819488 : Int) * 34359738368 = (23558869359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK)) = q11EdgeS000G023082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P04LogUp_exact : rup (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK) = q11EdgeS000G023082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogArgument = N3.frac (4288118818639400650711408002788702534190361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4288118818639400650711408002788702534190361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (4288118818639400650711408002788702534190361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK) = N3.frac (4288118818639400650711408002788702534190361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254062470229654177575668725169136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753883819489 : Int)-1) * 6254062470229654177575668725169136100000000 < (4288118818639400650711408002788702534190361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5817555120613286892783388869395800559067135 rfl
  have hInt18 : (4288118818639400650711408002788702534190361 : Int) * 1099511627776 ≤ (753883819489 : Int) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436507349616367284792279855773335540932864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK)) = N3.frac (753883819489) 1099511627776 := root129_rup_cert (753883819489 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P04LogUp = N3.frac (753883819489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753883819489 : Int) * 1099511627776 = (753883819489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P04LogArgument / pow2z q11EdgeS000G023082P04LogK)) = q11EdgeS000G023082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P04LogY_exact : logCoordinate q11EdgeS000G023082P04LogDown = q11EdgeS000G023082P04LogY := by
  have hBridge1 : q11EdgeS000G023082P04LogDown = N3.frac (23558869359) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((23558869359 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10800869009 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P04LogDown - (1 : Rat)) = N3.frac (-10800869009) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((23558869359 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57918607727 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P04LogDown + (1 : Rat)) = N3.frac (57918607727) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10800869009 : Int) * 34359738368 * (57918607727 : Int) = (-10800869009 : Int) * 34359738368 * (57918607727 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P04LogDown - (1 : Rat)) / (q11EdgeS000G023082P04LogDown + (1 : Rat))) = N3.frac (-10800869009) (57918607727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P04LogDown = ((q11EdgeS000G023082P04LogDown - (1 : Rat)) / (q11EdgeS000G023082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P04LogDown = N3.frac (-10800869009) (57918607727) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt23 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10800869009 : Int) * 57918607727 = (-10800869009 : Int) * 57918607727 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P04LogDown = q11EdgeS000G023082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P04LogH0 : Rat := ((212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116 : Rat) / 210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255)
def q11EdgeS000G023082P04LogH1 : Rat := ((21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381 : Rat) / 62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095)
def q11EdgeS000G023082P04LogH2 : Rat := ((3832593014456000769881874962210594907599546170845662871361316127136 : Rat) / 18685893972671339090207791518284117725624887567395917436505429575055)
def q11EdgeS000G023082P04LogH3 : Rat := ((1145048129215625394717333376447145234878028975 : Rat) / 7798403255822177598709447781589397976636493813)
def q11EdgeS000G023082P04LogH4 : Rat := ((37950145273521334950548 : Rat) / 332101946982376306546371)
def q11EdgeS000G023082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P04LogP1 : Rat := ((116658771349576642081 : Rat) / 3354565121034104106529)
def q11EdgeS000G023082P04LogP2 : Rat := ((13609268932792803993156513590627580010561 : Rat) / 11253107151258553533491266640100141380427841)
def q11EdgeS000G023082P04LogP3 : Rat := ((1587640592665572646188514171375472727620842974050072897017441 : Rat) / 37749280752871392101429881855119429748737146600799833205061473889)
def q11EdgeS000G023082P04LogP4 : Rat := ((185212200885079386131089500216292295288385220502354623641470136717635744871534721 : Rat) / 126632420557706398034360631177198108188534302960275494523210028717122473576504207921281)
def q11EdgeS000G023082P04LogP5 : Rat := ((21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401 : Rat) / 424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649)
def q11EdgeS000G023082P04LogP6 : Rat := ((2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481 : Rat) / 1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321)
theorem q11EdgeS000G023082P04LogH6_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 6 0 = q11EdgeS000G023082P04LogH6 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P04LogH5_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 5 1 = q11EdgeS000G023082P04LogH5 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116658771349576642081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3354565121034104106529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH6)) = q11EdgeS000G023082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 5 0 q11EdgeS000G023082P04LogH6 q11EdgeS000G023082P04LogH5 q11EdgeS000G023082P04LogH6_exact hBridge32
theorem q11EdgeS000G023082P04LogH4_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 4 2 = q11EdgeS000G023082P04LogH4 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH4 = N3.frac (37950145273521334950548) (332101946982376306546371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36900216331375145171819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116658771349576642081 : Int) * (1 : Int) * (36900216331375145171819 : Int) = (116658771349576642081 : Int) * 3354565121034104106529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH5) = N3.frac (116658771349576642081) (36900216331375145171819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36900216331375145171819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332101946982376306546371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36900216331375145171819 + (116658771349576642081 : Int) * 9) * (332101946982376306546371 : Int) = (37950145273521334950548 : Int) * 9 * 36900216331375145171819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH5)) = N3.frac (37950145273521334950548) (332101946982376306546371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332101946982376306546371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332101946982376306546371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37950145273521334950548 : Int) * 332101946982376306546371 = (37950145273521334950548 : Int) * 332101946982376306546371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH5)) = q11EdgeS000G023082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 4 1 q11EdgeS000G023082P04LogH5 q11EdgeS000G023082P04LogH4 q11EdgeS000G023082P04LogH5_exact hBridge32
theorem q11EdgeS000G023082P04LogH3_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 3 3 = q11EdgeS000G023082P04LogH3 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH3 = N3.frac (1145048129215625394717333376447145234878028975) (7798403255822177598709447781589397976636493813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P04LogH4 = N3.frac (37950145273521334950548) (332101946982376306546371) := rfl
  have hInt19 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332101946982376306546371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114057607974596799815635397369913996662356259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116658771349576642081 : Int) * (37950145273521334950548 : Int) * (1114057607974596799815635397369913996662356259 : Int) = (4427217320146942128813997011033034030810388 : Int) * 3354565121034104106529 * 332101946982376306546371 := rfl
  have hBridge23 : ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH4) = N3.frac (4427217320146942128813997011033034030810388) (1114057607974596799815635397369913996662356259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1114057607974596799815635397369913996662356259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7798403255822177598709447781589397976636493813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1114057607974596799815635397369913996662356259 + (4427217320146942128813997011033034030810388 : Int) * 7) * (7798403255822177598709447781589397976636493813 : Int) = (1145048129215625394717333376447145234878028975 : Int) * 7 * 1114057607974596799815635397369913996662356259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH4)) = N3.frac (1145048129215625394717333376447145234878028975) (7798403255822177598709447781589397976636493813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7798403255822177598709447781589397976636493813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7798403255822177598709447781589397976636493813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1145048129215625394717333376447145234878028975 : Int) * 7798403255822177598709447781589397976636493813 = (1145048129215625394717333376447145234878028975 : Int) * 7798403255822177598709447781589397976636493813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH4)) = q11EdgeS000G023082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 3 2 q11EdgeS000G023082P04LogH4 q11EdgeS000G023082P04LogH3 q11EdgeS000G023082P04LogH4_exact hBridge32
theorem q11EdgeS000G023082P04LogH2_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 2 4 = q11EdgeS000G023082P04LogH2 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH2 = N3.frac (3832593014456000769881874962210594907599546170845662871361316127136) (18685893972671339090207791518284117725624887567395917436505429575055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P04LogH3 = N3.frac (1145048129215625394717333376447145234878028975) (7798403255822177598709447781589397976636493813) := rfl
  have hInt19 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7798403255822177598709447781589397976636493813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3737178794534267818041558303656823545124977513479183487301085915011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116658771349576642081 : Int) * (1145048129215625394717333376447145234878028975 : Int) * (3737178794534267818041558303656823545124977513479183487301085915011 : Int) = (19082843984346590368063331710754272494913731473295876812046042425 : Int) * 3354565121034104106529 * 7798403255822177598709447781589397976636493813 := rfl
  have hBridge23 : ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH3) = N3.frac (19082843984346590368063331710754272494913731473295876812046042425) (3737178794534267818041558303656823545124977513479183487301085915011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3737178794534267818041558303656823545124977513479183487301085915011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18685893972671339090207791518284117725624887567395917436505429575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3737178794534267818041558303656823545124977513479183487301085915011 + (19082843984346590368063331710754272494913731473295876812046042425 : Int) * 5) * (18685893972671339090207791518284117725624887567395917436505429575055 : Int) = (3832593014456000769881874962210594907599546170845662871361316127136 : Int) * 5 * 3737178794534267818041558303656823545124977513479183487301085915011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH3)) = N3.frac (3832593014456000769881874962210594907599546170845662871361316127136) (18685893972671339090207791518284117725624887567395917436505429575055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18685893972671339090207791518284117725624887567395917436505429575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18685893972671339090207791518284117725624887567395917436505429575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3832593014456000769881874962210594907599546170845662871361316127136 : Int) * 18685893972671339090207791518284117725624887567395917436505429575055 = (3832593014456000769881874962210594907599546170845662871361316127136 : Int) * 18685893972671339090207791518284117725624887567395917436505429575055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH3)) = q11EdgeS000G023082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 2 3 q11EdgeS000G023082P04LogH3 q11EdgeS000G023082P04LogH2 q11EdgeS000G023082P04LogH3_exact hBridge32
theorem q11EdgeS000G023082P04LogH1_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 1 5 = q11EdgeS000G023082P04LogH1 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH1 = N3.frac (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381) (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P04LogH2 = N3.frac (3832593014456000769881874962210594907599546170845662871361316127136) (18685893972671339090207791518284117725624887567395917436505429575055) := rfl
  have hInt19 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18685893972671339090207791518284117725624887567395917436505429575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116658771349576642081 : Int) * (3832593014456000769881874962210594907599546170845662871361316127136 : Int) * (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) = (447105592149407279846099588322816093413310153008618879897090603007231062860914563610016 : Int) * 3354565121034104106529 * 18685893972671339090207791518284117725624887567395917436505429575055 := rfl
  have hBridge23 : ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH2) = N3.frac (447105592149407279846099588322816093413310153008618879897090603007231062860914563610016) (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 + (447105592149407279846099588322816093413310153008618879897090603007231062860914563610016 : Int) * 3) * (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) = (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381 : Int) * 3 * 62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH2)) = N3.frac (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381) (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381 : Int) * 62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 = (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381 : Int) * 62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH2)) = q11EdgeS000G023082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 1 4 q11EdgeS000G023082P04LogH2 q11EdgeS000G023082P04LogH1 q11EdgeS000G023082P04LogH2_exact hBridge32
theorem q11EdgeS000G023082P04LogH0_exact : hsum (q11EdgeS000G023082P04LogY ^ 2) 0 6 = q11EdgeS000G023082P04LogH0 := by
  have hBridge1 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt2 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge6 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge8 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P04LogH0 = N3.frac (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116) (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P04LogH1 = N3.frac (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381) (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095) := rfl
  have hInt19 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116658771349576642081 : Int) * (21341454984170962955515603732560503944521470141454075476226745341332439202984108870621381 : Int) * (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) = (2489667917265683162766284240376909204136457822906199246456871612501494440438849948273157047578698641902933861 : Int) * 3354565121034104106529 * 62683048176064667027008512432713063553324479965336369788988964214975624420369582921034095 := rfl
  have hBridge23 : ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH1) = N3.frac (2489667917265683162766284240376909204136457822906199246456871612501494440438849948273157047578698641902933861) (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 + (2489667917265683162766284240376909204136457822906199246456871612501494440438849948273157047578698641902933861 : Int) * 1) * (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) = (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116 : Int) * 1 * 210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH1)) = N3.frac (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116) (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116 : Int) * 210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 = (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116 : Int) * 210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P04LogY ^ 2) * q11EdgeS000G023082P04LogH1)) = q11EdgeS000G023082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 0 5 q11EdgeS000G023082P04LogH1 q11EdgeS000G023082P04LogH0 q11EdgeS000G023082P04LogH1_exact hBridge32
theorem q11EdgeS000G023082P04LogP0_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P04LogP0 := by
  have hBridge1 : q11EdgeS000G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P04LogP1_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P04LogP1 := by
  have hBridge1 : q11EdgeS000G023082P04LogP1 = N3.frac (116658771349576642081) (3354565121034104106529) := rfl
  have hBridge2 : q11EdgeS000G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt4 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge8 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge10 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116658771349576642081 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 1 * 3354565121034104106529 := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogP0 * (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116658771349576642081 : Int) * 3354565121034104106529 = (116658771349576642081 : Int) * 3354565121034104106529 := rfl
  have hBridge19 : (q11EdgeS000G023082P04LogP0 * (q11EdgeS000G023082P04LogY ^ 2)) = q11EdgeS000G023082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 0 q11EdgeS000G023082P04LogP0 q11EdgeS000G023082P04LogP1 q11EdgeS000G023082P04LogP0_exact hBridge19
theorem q11EdgeS000G023082P04LogP2_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P04LogP2 := by
  have hBridge1 : q11EdgeS000G023082P04LogP2 = N3.frac (13609268932792803993156513590627580010561) (11253107151258553533491266640100141380427841) := rfl
  have hBridge2 : q11EdgeS000G023082P04LogP1 = N3.frac (116658771349576642081) (3354565121034104106529) := rfl
  have hBridge3 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt4 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge8 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge10 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge9.trans hBridge8
  have hInt11 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11253107151258553533491266640100141380427841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116658771349576642081 : Int) * (116658771349576642081 : Int) * (11253107151258553533491266640100141380427841 : Int) = (13609268932792803993156513590627580010561 : Int) * 3354565121034104106529 * 3354565121034104106529 := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogP1 * (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (13609268932792803993156513590627580010561) (11253107151258553533491266640100141380427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11253107151258553533491266640100141380427841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11253107151258553533491266640100141380427841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13609268932792803993156513590627580010561 : Int) * 11253107151258553533491266640100141380427841 = (13609268932792803993156513590627580010561 : Int) * 11253107151258553533491266640100141380427841 := rfl
  have hBridge19 : (q11EdgeS000G023082P04LogP1 * (q11EdgeS000G023082P04LogY ^ 2)) = q11EdgeS000G023082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 1 q11EdgeS000G023082P04LogP1 q11EdgeS000G023082P04LogP2 q11EdgeS000G023082P04LogP1_exact hBridge19
theorem q11EdgeS000G023082P04LogP3_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P04LogP3 := by
  have hBridge1 : q11EdgeS000G023082P04LogP3 = N3.frac (1587640592665572646188514171375472727620842974050072897017441) (37749280752871392101429881855119429748737146600799833205061473889) := rfl
  have hBridge2 : q11EdgeS000G023082P04LogP2 = N3.frac (13609268932792803993156513590627580010561) (11253107151258553533491266640100141380427841) := rfl
  have hBridge3 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt4 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge8 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge10 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge9.trans hBridge8
  have hInt11 : (11253107151258553533491266640100141380427841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37749280752871392101429881855119429748737146600799833205061473889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13609268932792803993156513590627580010561 : Int) * (116658771349576642081 : Int) * (37749280752871392101429881855119429748737146600799833205061473889 : Int) = (1587640592665572646188514171375472727620842974050072897017441 : Int) * 11253107151258553533491266640100141380427841 * 3354565121034104106529 := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogP2 * (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (1587640592665572646188514171375472727620842974050072897017441) (37749280752871392101429881855119429748737146600799833205061473889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37749280752871392101429881855119429748737146600799833205061473889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37749280752871392101429881855119429748737146600799833205061473889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1587640592665572646188514171375472727620842974050072897017441 : Int) * 37749280752871392101429881855119429748737146600799833205061473889 = (1587640592665572646188514171375472727620842974050072897017441 : Int) * 37749280752871392101429881855119429748737146600799833205061473889 := rfl
  have hBridge19 : (q11EdgeS000G023082P04LogP2 * (q11EdgeS000G023082P04LogY ^ 2)) = q11EdgeS000G023082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 2 q11EdgeS000G023082P04LogP2 q11EdgeS000G023082P04LogP3 q11EdgeS000G023082P04LogP2_exact hBridge19
theorem q11EdgeS000G023082P04LogP4_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P04LogP4 := by
  have hBridge1 : q11EdgeS000G023082P04LogP4 = N3.frac (185212200885079386131089500216292295288385220502354623641470136717635744871534721) (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281) := rfl
  have hBridge2 : q11EdgeS000G023082P04LogP3 = N3.frac (1587640592665572646188514171375472727620842974050072897017441) (37749280752871392101429881855119429748737146600799833205061473889) := rfl
  have hBridge3 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt4 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge8 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge10 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge9.trans hBridge8
  have hInt11 : (37749280752871392101429881855119429748737146600799833205061473889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1587640592665572646188514171375472727620842974050072897017441 : Int) * (116658771349576642081 : Int) * (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 : Int) = (185212200885079386131089500216292295288385220502354623641470136717635744871534721 : Int) * 37749280752871392101429881855119429748737146600799833205061473889 * 3354565121034104106529 := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogP3 * (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (185212200885079386131089500216292295288385220502354623641470136717635744871534721) (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185212200885079386131089500216292295288385220502354623641470136717635744871534721 : Int) * 126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 = (185212200885079386131089500216292295288385220502354623641470136717635744871534721 : Int) * 126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 := rfl
  have hBridge19 : (q11EdgeS000G023082P04LogP3 * (q11EdgeS000G023082P04LogY ^ 2)) = q11EdgeS000G023082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 3 q11EdgeS000G023082P04LogP3 q11EdgeS000G023082P04LogP4 q11EdgeS000G023082P04LogP3_exact hBridge19
theorem q11EdgeS000G023082P04LogP5_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P04LogP5 := by
  have hBridge1 : q11EdgeS000G023082P04LogP5 = N3.frac (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401) (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649) := rfl
  have hBridge2 : q11EdgeS000G023082P04LogP4 = N3.frac (185212200885079386131089500216292295288385220502354623641470136717635744871534721) (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281) := rfl
  have hBridge3 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt4 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge8 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge10 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge9.trans hBridge8
  have hInt11 : (126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185212200885079386131089500216292295288385220502354623641470136717635744871534721 : Int) * (116658771349576642081 : Int) * (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 : Int) = (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401 : Int) * 126632420557706398034360631177198108188534302960275494523210028717122473576504207921281 * 3354565121034104106529 := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogP4 * (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401) (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401 : Int) * 424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 = (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401 : Int) * 424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 := rfl
  have hBridge19 : (q11EdgeS000G023082P04LogP4 * (q11EdgeS000G023082P04LogY ^ 2)) = q11EdgeS000G023082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 4 q11EdgeS000G023082P04LogP4 q11EdgeS000G023082P04LogP5 q11EdgeS000G023082P04LogP4_exact hBridge19
theorem q11EdgeS000G023082P04LogP6_exact : (q11EdgeS000G023082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P04LogP6 := by
  have hBridge1 : q11EdgeS000G023082P04LogP6 = N3.frac (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481) (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321) := rfl
  have hBridge2 : q11EdgeS000G023082P04LogP5 = N3.frac (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401) (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649) := rfl
  have hBridge3 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hInt4 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge8 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge10 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge9.trans hBridge8
  have hInt11 : (424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21606627794204332681325013965055962908800094193274495904183336069131026874373880381176215488181194401 : Int) * (116658771349576642081 : Int) * (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 : Int) = (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481 : Int) * 424796701195003936165334281473042655404512507779986263563114882812275136227395035047654243378365132870143649 * 3354565121034104106529 := rfl
  have hBridge15 : (q11EdgeS000G023082P04LogP5 * (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481) (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481 : Int) * 1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 = (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481 : Int) * 1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 := rfl
  have hBridge19 : (q11EdgeS000G023082P04LogP5 * (q11EdgeS000G023082P04LogY ^ 2)) = q11EdgeS000G023082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04LogY ^ 2) 5 q11EdgeS000G023082P04LogP5 q11EdgeS000G023082P04LogP6 q11EdgeS000G023082P04LogP5_exact hBridge19
def q11EdgeS000G023082P04LogPositive : QI := ⟨((1109309645945 : Rat) / 1099511627776), ((1109309647451 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P04LogPositive_exact : logPos q11EdgeS000G023082P04LogArgument q11EdgeS000G023082P04LogK = q11EdgeS000G023082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P04LogArgument q11EdgeS000G023082P04LogK q11EdgeS000G023082P04LogDown q11EdgeS000G023082P04LogUp q11EdgeS000G023082P04LogY q11EdgeS000G023082P04LogH0 q11EdgeS000G023082P04LogP6 q11EdgeS000G023082P04LogPositive
    q11EdgeS000G023082P04LogDown_exact q11EdgeS000G023082P04LogUp_exact q11EdgeS000G023082P04LogY_exact q11EdgeS000G023082P04LogH0_exact q11EdgeS000G023082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04LogDown = N3.frac (23558869359) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G023082P04LogUp = N3.frac (753883819489) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P04LogY = N3.frac (-10800869009) (57918607727) := rfl
  have hBridge7 : q11EdgeS000G023082P04LogH0 = N3.frac (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116) (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255) := rfl
  have hBridge8 : q11EdgeS000G023082P04LogP6 = N3.frac (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481) (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (23558869359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23558869358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57918607727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57918607726 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10800869009 : Int) * 1 < (0 : Int) * 57918607727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10800869008 rfl
  have hBridge16 : q11EdgeS000G023082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082P04LogY) = N3.frac (10800869009) (57918607727) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10800869009) (57918607727))
  have hInt18 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10800869009 : Int) * (212764035008792631564606753569533023629370149173999399710198738604577686872999392296862007519869439412624040116 : Int) * (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) = (-2298036471956259376773716265901269361520528746403157064914489137025075043679485255135010184970882779878014158257277165044 : Int) * 57918607727 * 210274367091526948401840469329156114425233691351093200463741866992076192432560542348588850472290740770721106255 := rfl
  have hBridge22 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0) = N3.frac (-2298036471956259376773716265901269361520528746403157064914489137025075043679485255135010184970882779878014158257277165044) (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2298036471956259376773716265901269361520528746403157064914489137025075043679485255135010184970882779878014158257277165044 : Int) * (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) = (-4596072943912518753547432531802538723041057492806314129828978274050150087358970510270020369941765559756028316514554330088 : Int) * 1 * 12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) = N3.frac (-4596072943912518753547432531802538723041057492806314129828978274050150087358970510270020369941765559756028316514554330088) (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82534490790601488790595229753249383843342384137753997089814207507027095529444811516244791569439544961341644562188202167198129504379687048367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10800869009 : Int) * (2520602651479490764470465312640271018856899060176061330807966636587195176775582734124018966267928895634787251793458188481 : Int) * (82534490790601488790595229753249383843342384137753997089814207507027095529444811516244791569439544961341644562188202167198129504379687048367 : Int) = (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * 57918607727 * 1425008197359106535668663065776622269657452122368659593760579960824773703722438091614190565148139769636449164540329147529028784321 := rfl
  have hBridge32 : ((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) = N3.frac (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329) (82534490790601488790595229753249383843342384137753997089814207507027095529444811516244791569439544961341644562188202167198129504379687048367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57918607727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10800869009 : Int) * (-10800869009 : Int) * (3354565121034104106529 : Int) = (116658771349576642081 : Int) * 57918607727 * 57918607727 := rfl
  have hBridge37 : (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) = N3.frac (116658771349576642081) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082P04LogY ^ 2) = (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogY) := pow_two q11EdgeS000G023082P04LogY
  have hBridge39 : (q11EdgeS000G023082P04LogY ^ 2) = N3.frac (116658771349576642081) (3354565121034104106529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3354565121034104106529 - (116658771349576642081 : Int) * 1) * (3354565121034104106529 : Int) = (3237906349684527464448 : Int) * 1 * 3354565121034104106529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2)) = N3.frac (3237906349684527464448) (3354565121034104106529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (82534490790601488790595229753249383843342384137753997089814207507027095529444811516244791569439544961341644562188202167198129504379687048367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3354565121034104106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79664261135728548984096740381991141562800221563127603667960273113732638974636254809598244806344353386290031696742529307844379243293079240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3237906349684527464448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * 3354565121034104106529 * (79664261135728548984096740381991141562800221563127603667960273113732638974636254809598244806344353386290031696742529307844379243293079240704 : Int) = (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * 82534490790601488790595229753249383843342384137753997089814207507027095529444811516244791569439544961341644562188202167198129504379687048367 * (3237906349684527464448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))) = N3.frac (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329) (79664261135728548984096740381991141562800221563127603667960273113732638974636254809598244806344353386290031696742529307844379243293079240704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (79664261135728548984096740381991141562800221563127603667960273113732638974636254809598244806344353386290031696742529307844379243293079240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * (39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 : Int) = (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * 1 * 79664261135728548984096740381991141562800221563127603667960273113732638974636254809598244806344353386290031696742529307844379243293079240704 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2)))) = N3.frac (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329) (39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G023082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G023082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753883819489 : Int) * 34359738368 - (23558869359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G023082P04LogUp - q11EdgeS000G023082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753883819488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23558869359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (753883819488 : Int) = (1 : Int) * 1099511627776 * (23558869359 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082P04LogUp - q11EdgeS000G023082P04LogDown) / q11EdgeS000G023082P04LogDown) = N3.frac (1) (753883819488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4596072943912518753547432531802538723041057492806314129828978274050150087358970510270020369941765559756028316514554330088 : Int) * 39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 - (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * 12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385) * (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 : Int) = (-826758544203336422397314924753539853452381934418179414325601982859859001763274425786651214460164468722650300699172101632565255772698579177063 : Int) * 12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 * 39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) = N3.frac (-826758544203336422397314924753539853452381934418179414325601982859859001763274425786651214460164468722650300699172101632565255772698579177063) (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (208927839396718511301294361162639273927403077410317335211649657309307820492028904653926060883948299228952014127771335217067759436660736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-826758544203336422397314924753539853452381934418179414325601982859859001763274425786651214460164468722650300699172101632565255772698579177063 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360) * (208927839396718511301294361162639273927403077410317335211649657309307820492028904653926060883948299228952014127771335217067759436660736000000000000000000000 : Int) = (210789646689018673465197111159696355257570113325633774387772166954128803852131736777858727021865209200591474312237201486955179995105725971829175145090917449 : Int) * 2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogK : Rat) * L2.lo)) = N3.frac (210789646689018673465197111159696355257570113325633774387772166954128803852131736777858727021865209200591474312237201486955179995105725971829175145090917449) (208927839396718511301294361162639273927403077410317335211649657309307820492028904653926060883948299228952014127771335217067759436660736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4596072943912518753547432531802538723041057492806314129828978274050150087358970510270020369941765559756028316514554330088 : Int) * 39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 + (27224699062368059797070767091105799212932335664896846911607063775420601911069668100915603215291489599477369010204242216901713685329 : Int) * 12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385) * (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 : Int) = (-826758541208619525536828347075755473430744020995622491186948822583081986467008215568987723359448115040586444756661510510098611913510073790873 : Int) * 12178798582617347229935567707908967835338636239668159710276439680900670406797239954466288922510466097793641400102831032385 * 39832130567864274492048370190995570781400110781563801833980136556866319487318127404799122403172176693145015848371264653922189621646539620352 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) = N3.frac (-826758541208619525536828347075755473430744020995622491186948822583081986467008215568987723359448115040586444756661510510098611913510073790873) (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753883819488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (243418575692503899673628928944972932553000676998445455652100834514183063533610778584883525797163302013663985740046617329524492132284408791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-826758541208619525536828347075755473430744020995622491186948822583081986467008215568987723359448115040586444756661510510098611913510073790873 : Int) * 753883819488 + (1 : Int) * 2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360) * (243418575692503899673628928944972932553000676998445455652100834514183063533610778584883525797163302013663985740046617329524492132284408791040 : Int) = (-91862060133968172333617269055115734976918084447674749911299158287946503783070140895185863325694869325147447379704733096367788297049838496017 : Int) * 2190767181232535097062660360504756392977006092986009100868907510627647571802497007263951732174469718122975871660419555965720429190559679119360 * 753883819488 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogUp - q11EdgeS000G023082P04LogDown) / q11EdgeS000G023082P04LogDown)) = N3.frac (-91862060133968172333617269055115734976918084447674749911299158287946503783070140895185863325694869325147447379704733096367788297049838496017) (243418575692503899673628928944972932553000676998445455652100834514183063533610778584883525797163302013663985740046617329524492132284408791040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (243418575692503899673628928944972932553000676998445455652100834514183063533610778584883525797163302013663985740046617329524492132284408791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23214204377413167922366040129182141547489230823368592801294406367700868943558767183769562320438699914328001569752370579674195492962304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-91862060133968172333617269055115734976918084447674749911299158287946503783070140895185863325694869325147447379704733096367788297049838496017 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 243418575692503899673628928944972932553000676998445455652100834514183063533610778584883525797163302013663985740046617329524492132284408791040) * (23214204377413167922366040129182141547489230823368592801294406367700868943558767183769562320438699914328001569752370579674195492962304000000000000000000000 : Int) = (23421071886099363081969857723806815284727551000547555118499220189150048703065552743138564058190546828779064130046238380700813516278274207551838900542467519 : Int) * 243418575692503899673628928944972932553000676998445455652100834514183063533610778584883525797163302013663985740046617329524492132284408791040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogUp - q11EdgeS000G023082P04LogDown) / q11EdgeS000G023082P04LogDown)) + ((q11EdgeS000G023082P04LogK : Rat) * L2.hi)) = N3.frac (23421071886099363081969857723806815284727551000547555118499220189150048703065552743138564058190546828779064130046238380700813516278274207551838900542467519) (23214204377413167922366040129182141547489230823368592801294406367700868943558767183769562320438699914328001569752370579674195492962304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (208927839396718511301294361162639273927403077410317335211649657309307820492028904653926060883948299228952014127771335217067759436660736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109309645945 : Int) * 208927839396718511301294361162639273927403077410317335211649657309307820492028904653926060883948299228952014127771335217067759436660736000000000000000000000 ≤ (210789646689018673465197111159696355257570113325633774387772166954128803852131736777858727021865209200591474312237201486955179995105725971829175145090917449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143216359312765174338223132985913613773829410211150128792157344392985195860532910197051360451428337562957621579631644617214771260980363986315619863231463424 rfl
  have hInt115 : (210789646689018673465197111159696355257570113325633774387772166954128803852131736777858727021865209200591474312237201486955179995105725971829175145090917449 : Int) * 1099511627776 < ((1109309645945 : Int)+1) * 208927839396718511301294361162639273927403077410317335211649657309307820492028904653926060883948299228952014127771335217067759436660736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65711480083953336963071228176725660153573667199167206419492312916322624631495994456874700432519961665994392548139690599852988175680372013684380136768536575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogK : Rat) * L2.lo))) = N3.frac (1109309645945) 1099511627776 := root129_rdn_cert (1109309645945 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23214204377413167922366040129182141547489230823368592801294406367700868943558767183769562320438699914328001569752370579674195492962304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109309647451 : Int)-1) * 23214204377413167922366040129182141547489230823368592801294406367700868943558767183769562320438699914328001569752370579674195492962304000000000000000000000 < (23421071886099363081969857723806815284727551000547555118499220189150048703065552743138564058190546828779064130046238380700813516278274207551838900542467519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3373118585997436914363804192070435943412893831652328947726668579453604857422043013678397586882939291984120569943914770155140949674061437566631231298207743 rfl
  have hInt119 : (23421071886099363081969857723806815284727551000547555118499220189150048703065552743138564058190546828779064130046238380700813516278274207551838900542467519 : Int) * 1099511627776 ≤ (1109309647451 : Int) * 23214204377413167922366040129182141547489230823368592801294406367700868943558767183769562320438699914328001569752370579674195492962304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19841085791415731008002235937111705604076336991716263853567737788247264086136724170091164733555760622343880999808455809519054543288242562433368768701792256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogUp - q11EdgeS000G023082P04LogDown) / q11EdgeS000G023082P04LogDown)) + ((q11EdgeS000G023082P04LogK : Rat) * L2.hi))) = N3.frac (1109309647451) 1099511627776 := root129_rup_cert (1109309647451 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082P04LogPositive.lo = N3.frac (1109309645945) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G023082P04LogPositive.hi = N3.frac (1109309647451) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109309645945 : Int) * 1099511627776 = (1109309645945 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogK : Rat) * L2.lo))) = q11EdgeS000G023082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109309647451 : Int) * 1099511627776 = (1109309647451 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082P04LogY * q11EdgeS000G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P04LogY) * q11EdgeS000G023082P04LogP6) / ((1 : Rat) - (q11EdgeS000G023082P04LogY ^ 2))))) + ((q11EdgeS000G023082P04LogUp - q11EdgeS000G023082P04LogDown) / q11EdgeS000G023082P04LogDown)) + ((q11EdgeS000G023082P04LogK : Rat) * L2.hi))) = q11EdgeS000G023082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082P04LogValue : QI := ⟨((1109309645945 : Rat) / 1099511627776), ((1109309647451 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P04LogValue_exact : logI q11EdgeS000G023082P04LogArgument = q11EdgeS000G023082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P04LogArgument q11EdgeS000G023082P04LogK q11EdgeS000G023082P04LogPositive q11EdgeS000G023082P04LogValue q11EdgeS000G023082P04LogK_exact q11EdgeS000G023082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04LogArgument = N3.frac (4288118818639400650711408002788702534190361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (4288118818639400650711408002788702534190361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4288118818639400650711408002788702534190360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P04LogPositive.lo = N3.frac (1109309645945) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082P04LogPositive.hi = N3.frac (1109309647451) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P04LogValue.lo = N3.frac (1109309645945) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082P04LogValue.hi = N3.frac (1109309647451) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109309645945 : Int) * 1099511627776 = (1109309645945 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082P04LogPositive.lo = q11EdgeS000G023082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109309647451 : Int) * 1099511627776 = (1109309647451 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P04LogPositive.hi = q11EdgeS000G023082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P04AtanMagnitude : Rat := ((2070134355837015588731 : Rat) / 51600071925000000000)
def q11EdgeS000G023082P04AtanReduced : Rat := ((51600071925000000000 : Rat) / 2070134355837015588731)
def q11EdgeS000G023082P04AtanRatio : Rat := ((51600071925000000000 : Rat) / 2070134355837015588731)
def q11EdgeS000G023082P04AtanDown : Rat := ((27406375299 : Rat) / 1099511627776)
def q11EdgeS000G023082P04AtanUp : Rat := ((6851593825 : Rat) / 274877906944)
def q11EdgeS000G023082P04AtanIndex : Nat := 0
theorem q11EdgeS000G023082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P04AtanArgument = q11EdgeS000G023082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P04AtanArgument = N3.frac (2070134355837015588731) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (2070134355837015588731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070134355837015588731 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P04AtanMagnitude = N3.frac (2070134355837015588731) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070134355837015588731 : Int) * 51600071925000000000 = (2070134355837015588731 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082P04AtanArgument = q11EdgeS000G023082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P04AtanMagnitude = q11EdgeS000G023082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P04AtanMagnitude = N3.frac (2070134355837015588731) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (2070134355837015588731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018534283912015588730 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (2070134355837015588731 : Int) = (51600071925000000000 : Int) * 1 * (2070134355837015588731 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P04AtanMagnitude) = N3.frac (51600071925000000000) (2070134355837015588731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P04AtanReduced = N3.frac (51600071925000000000) (2070134355837015588731) := rfl
  have hInt14 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 2070134355837015588731 = (51600071925000000000 : Int) * 2070134355837015588731 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P04AtanMagnitude) = q11EdgeS000G023082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P04AtanIndex_exact : atIdx q11EdgeS000G023082P04AtanReduced = q11EdgeS000G023082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P04AtanReduced = N3.frac (51600071925000000000) (2070134355837015588731) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2070134355837015588731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070134355837015588730 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 2070134355837015588731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657333780437015588730 rfl
  have hBridge13 : q11EdgeS000G023082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P04AtanIndex]
theorem q11EdgeS000G023082P04AtanRatio_exact : (q11EdgeS000G023082P04AtanReduced - (q11EdgeS000G023082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P04AtanReduced * ((q11EdgeS000G023082P04AtanIndex : Rat) / 4)) = q11EdgeS000G023082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P04AtanReduced = N3.frac (51600071925000000000) (2070134355837015588731) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 2070134355837015588731) * (2070134355837015588731 : Int) = (51600071925000000000 : Int) * 2070134355837015588731 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P04AtanReduced - ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (2070134355837015588731) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2070134355837015588731 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P04AtanReduced * ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P04AtanReduced * ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (2070134355837015588731 : Int) = (51600071925000000000 : Int) * 2070134355837015588731 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P04AtanReduced - ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P04AtanReduced * ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (2070134355837015588731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P04AtanRatio = N3.frac (51600071925000000000) (2070134355837015588731) := rfl
  have hInt35 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2070134355837015588731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 2070134355837015588731 = (51600071925000000000 : Int) * 2070134355837015588731 := rfl
  have hBridge38 : ((q11EdgeS000G023082P04AtanReduced - ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P04AtanReduced * ((q11EdgeS000G023082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P04AtanDown_exact : rdn q11EdgeS000G023082P04AtanRatio = q11EdgeS000G023082P04AtanDown := by
  have hBridge1 : q11EdgeS000G023082P04AtanRatio = N3.frac (51600071925000000000) (2070134355837015588731) := rfl
  have hInt2 : 0 < (2070134355837015588731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27406375299 : Int) * 2070134355837015588731 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192567287924778844431 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((27406375299 : Int)+1) * 2070134355837015588731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877567067912236744299 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P04AtanRatio) = N3.frac (27406375299) 1099511627776 := root129_rdn_cert (27406375299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27406375299 : Int) * 1099511627776 = (27406375299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P04AtanRatio) = q11EdgeS000G023082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P04AtanUp_exact : rup q11EdgeS000G023082P04AtanRatio = q11EdgeS000G023082P04AtanUp := by
  have hBridge1 : q11EdgeS000G023082P04AtanRatio = N3.frac (51600071925000000000) (2070134355837015588731) := rfl
  have hInt2 : 0 < (2070134355837015588731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27406375300 : Int)-1) * 2070134355837015588731 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192567287924778844430 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (27406375300 : Int) * 2070134355837015588731 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1877567067912236744300 rfl
  have hBridge5 : (rup q11EdgeS000G023082P04AtanRatio) = N3.frac (27406375300) 1099511627776 := root129_rup_cert (27406375300 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P04AtanUp = N3.frac (6851593825) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27406375300 : Int) * 274877906944 = (6851593825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P04AtanRatio) = q11EdgeS000G023082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P04AtanH0 : Rat := ((993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G023082P04AtanH1 : Rat := ((822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G023082P04AtanH2 : Rat := ((135986877029454909664243745625452118674694563650135943183269405147905870677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G023082P04AtanH3 : Rat := ((16068753211155705364987468584801945658203800719415 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G023082P04AtanH4 : Rat := ((13291424031097654185713327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P04AtanP1 : Rat := ((751109407029637339401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082P04AtanP2 : Rat := ((564165341328413417845964062300770067038801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082P04AtanP3 : Rat := ((423749894991857554228356484847585727949320696521497468273098201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082P04AtanP4 : Rat := ((318282532356205216843942974384586165301524806391766595356809444365848847740839517601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082P04AtanP5 : Rat := ((239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082P04AtanP6 : Rat := ((179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082P04AtanH6_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 6 0 = q11EdgeS000G023082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P04AtanH5_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 5 1 = q11EdgeS000G023082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-751109407029637339401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH6)) = q11EdgeS000G023082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P04AtanDown ^ 2) 5 0 q11EdgeS000G023082P04AtanH6 q11EdgeS000G023082P04AtanH5 q11EdgeS000G023082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ab8b11b1aa605755 : q11EdgeS000G023082P04AtanH4 = N3.frac (13291424031097654185713327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanH4_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 4 2 = q11EdgeS000G023082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH4 = N3.frac (13291424031097654185713327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab8b11b1aa605755
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-751109407029637339401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-751109407029637339401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH5) = N3.frac (-751109407029637339401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-751109407029637339401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291424031097654185713327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH5)) = N3.frac (13291424031097654185713327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291424031097654185713327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291424031097654185713327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH5)) = q11EdgeS000G023082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P04AtanDown ^ 2) 4 1 q11EdgeS000G023082P04AtanH5 q11EdgeS000G023082P04AtanH4 q11EdgeS000G023082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c197e4327f4a77a8 : q11EdgeS000G023082P04AtanH3 = N3.frac (16068753211155705364987468584801945658203800719415) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanH3_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 3 3 = q11EdgeS000G023082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH3 = N3.frac (16068753211155705364987468584801945658203800719415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c197e4327f4a77a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P04AtanH4 = N3.frac (13291424031097654185713327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab8b11b1aa605755
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-751109407029637339401 : Int) * (13291424031097654185713327 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1109257069175247893294939296738222573065321903 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH4) = N3.frac (-1109257069175247893294939296738222573065321903) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1109257069175247893294939296738222573065321903 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068753211155705364987468584801945658203800719415 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH4)) = N3.frac (16068753211155705364987468584801945658203800719415) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068753211155705364987468584801945658203800719415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068753211155705364987468584801945658203800719415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH4)) = q11EdgeS000G023082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P04AtanDown ^ 2) 3 2 q11EdgeS000G023082P04AtanH4 q11EdgeS000G023082P04AtanH3 q11EdgeS000G023082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_510a9ce1faf2ddf3 : q11EdgeS000G023082P04AtanH2 = N3.frac (135986877029454909664243745625452118674694563650135943183269405147905870677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanH2_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 2 4 = q11EdgeS000G023082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH2 = N3.frac (135986877029454909664243745625452118674694563650135943183269405147905870677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510a9ce1faf2ddf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P04AtanH3 = N3.frac (16068753211155705364987468584801945658203800719415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c197e4327f4a77a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-751109407029637339401 : Int) * (16068753211155705364987468584801945658203800719415 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12069391696136742734032386350521408804339281857343318418854470325170415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH3) = N3.frac (-12069391696136742734032386350521408804339281857343318418854470325170415) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12069391696136742734032386350521408804339281857343318418854470325170415 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135986877029454909664243745625452118674694563650135943183269405147905870677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH3)) = N3.frac (135986877029454909664243745625452118674694563650135943183269405147905870677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135986877029454909664243745625452118674694563650135943183269405147905870677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135986877029454909664243745625452118674694563650135943183269405147905870677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH3)) = q11EdgeS000G023082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P04AtanDown ^ 2) 2 3 q11EdgeS000G023082P04AtanH3 q11EdgeS000G023082P04AtanH2 q11EdgeS000G023082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1af3b2adfc95ab24 : q11EdgeS000G023082P04AtanH1 = N3.frac (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanH1_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 1 5 = q11EdgeS000G023082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH1 = N3.frac (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1af3b2adfc95ab24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P04AtanH2 = N3.frac (135986877029454909664243745625452118674694563650135943183269405147905870677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510a9ce1faf2ddf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-751109407029637339401 : Int) * (135986877029454909664243745625452118674694563650135943183269405147905870677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-102141022569406087959752694711937171807736493074613816846679851589798133521208021432654662644477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH2) = N3.frac (-102141022569406087959752694711937171807736493074613816846679851589798133521208021432654662644477) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-102141022569406087959752694711937171807736493074613816846679851589798133521208021432654662644477 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH2)) = N3.frac (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH2)) = q11EdgeS000G023082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P04AtanDown ^ 2) 1 4 q11EdgeS000G023082P04AtanH2 q11EdgeS000G023082P04AtanH1 q11EdgeS000G023082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44dd91db89b8877e : q11EdgeS000G023082P04AtanH0 = N3.frac (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanH0_exact : hsum (-q11EdgeS000G023082P04AtanDown ^ 2) 0 6 = q11EdgeS000G023082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge8 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (-751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P04AtanH0 = N3.frac (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44dd91db89b8877e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P04AtanH1 = N3.frac (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1af3b2adfc95ab24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-751109407029637339401 : Int) * (822048585761842163458204098791141752606618031628087474979070979456785200024982987694542439482648329 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-205816141933709747854341507427128937802366658648661447639261840630388978568990532885943387780566511326358884792299503643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH1) = N3.frac (-205816141933709747854341507427128937802366658648661447639261840630388978568990532885943387780566511326358884792299503643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-205816141933709747854341507427128937802366658648661447639261840630388978568990532885943387780566511326358884792299503643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH1)) = N3.frac (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P04AtanDown ^ 2)) * q11EdgeS000G023082P04AtanH1)) = q11EdgeS000G023082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P04AtanDown ^ 2) 0 5 q11EdgeS000G023082P04AtanH1 q11EdgeS000G023082P04AtanH0 q11EdgeS000G023082P04AtanH1_exact hBridge33
theorem q11EdgeS000G023082P04AtanP0_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac9276446d3008ba : q11EdgeS000G023082P04AtanP1 = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanP1_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP1 = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac9276446d3008ba
  have hBridge2 : q11EdgeS000G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge10 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (751109407029637339401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04AtanP0 * (q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751109407029637339401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (751109407029637339401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P04AtanP0 * (q11EdgeS000G023082P04AtanDown ^ 2)) = q11EdgeS000G023082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04AtanDown ^ 2) 0 q11EdgeS000G023082P04AtanP0 q11EdgeS000G023082P04AtanP1 q11EdgeS000G023082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e6341a8d51df1bf5 : q11EdgeS000G023082P04AtanP2 = N3.frac (564165341328413417845964062300770067038801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanP2_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP2 = N3.frac (564165341328413417845964062300770067038801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6341a8d51df1bf5
  have hBridge2 : q11EdgeS000G023082P04AtanP1 = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac9276446d3008ba
  have hBridge3 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge10 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (751109407029637339401 : Int) * (751109407029637339401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (564165341328413417845964062300770067038801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04AtanP1 * (q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (564165341328413417845964062300770067038801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564165341328413417845964062300770067038801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (564165341328413417845964062300770067038801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P04AtanP1 * (q11EdgeS000G023082P04AtanDown ^ 2)) = q11EdgeS000G023082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04AtanDown ^ 2) 1 q11EdgeS000G023082P04AtanP1 q11EdgeS000G023082P04AtanP2 q11EdgeS000G023082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc7712ea541c97cc : q11EdgeS000G023082P04AtanP3 = N3.frac (423749894991857554228356484847585727949320696521497468273098201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanP3_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP3 = N3.frac (423749894991857554228356484847585727949320696521497468273098201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc7712ea541c97cc
  have hBridge2 : q11EdgeS000G023082P04AtanP2 = N3.frac (564165341328413417845964062300770067038801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6341a8d51df1bf5
  have hBridge3 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge10 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564165341328413417845964062300770067038801 : Int) * (751109407029637339401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (423749894991857554228356484847585727949320696521497468273098201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04AtanP2 * (q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (423749894991857554228356484847585727949320696521497468273098201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423749894991857554228356484847585727949320696521497468273098201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (423749894991857554228356484847585727949320696521497468273098201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P04AtanP2 * (q11EdgeS000G023082P04AtanDown ^ 2)) = q11EdgeS000G023082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04AtanDown ^ 2) 2 q11EdgeS000G023082P04AtanP2 q11EdgeS000G023082P04AtanP3 q11EdgeS000G023082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb40cdedcab9914a : q11EdgeS000G023082P04AtanP4 = N3.frac (318282532356205216843942974384586165301524806391766595356809444365848847740839517601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanP4_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP4 = N3.frac (318282532356205216843942974384586165301524806391766595356809444365848847740839517601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb40cdedcab9914a
  have hBridge2 : q11EdgeS000G023082P04AtanP3 = N3.frac (423749894991857554228356484847585727949320696521497468273098201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc7712ea541c97cc
  have hBridge3 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge10 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423749894991857554228356484847585727949320696521497468273098201 : Int) * (751109407029637339401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (318282532356205216843942974384586165301524806391766595356809444365848847740839517601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04AtanP3 * (q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (318282532356205216843942974384586165301524806391766595356809444365848847740839517601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318282532356205216843942974384586165301524806391766595356809444365848847740839517601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (318282532356205216843942974384586165301524806391766595356809444365848847740839517601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P04AtanP3 * (q11EdgeS000G023082P04AtanDown ^ 2)) = q11EdgeS000G023082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04AtanDown ^ 2) 3 q11EdgeS000G023082P04AtanP3 q11EdgeS000G023082P04AtanP4 q11EdgeS000G023082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb08b065ff238b4d : q11EdgeS000G023082P04AtanP5 = N3.frac (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanP5_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP5 = N3.frac (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb08b065ff238b4d
  have hBridge2 : q11EdgeS000G023082P04AtanP4 = N3.frac (318282532356205216843942974384586165301524806391766595356809444365848847740839517601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb40cdedcab9914a
  have hBridge3 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge10 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318282532356205216843942974384586165301524806391766595356809444365848847740839517601 : Int) * (751109407029637339401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04AtanP4 * (q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P04AtanP4 * (q11EdgeS000G023082P04AtanDown ^ 2)) = q11EdgeS000G023082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04AtanDown ^ 2) 4 q11EdgeS000G023082P04AtanP4 q11EdgeS000G023082P04AtanP5 q11EdgeS000G023082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9eec8fda8a083b13 : q11EdgeS000G023082P04AtanP6 = N3.frac (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanP6_exact : (q11EdgeS000G023082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P04AtanP6 = N3.frac (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eec8fda8a083b13
  have hBridge2 : q11EdgeS000G023082P04AtanP5 = N3.frac (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb08b065ff238b4d
  have hBridge3 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27406375299 : Int) * (27406375299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751109407029637339401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P04AtanDown ^ 2) = (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanDown) := pow_two q11EdgeS000G023082P04AtanDown
  have hBridge10 : (q11EdgeS000G023082P04AtanDown ^ 2) = N3.frac (751109407029637339401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239065004145960660630811037271833444542957702808679997310715695928196211277408149261413205478813950297001 : Int) * (751109407029637339401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P04AtanP5 * (q11EdgeS000G023082P04AtanDown ^ 2)) = N3.frac (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P04AtanP5 * (q11EdgeS000G023082P04AtanDown ^ 2)) = q11EdgeS000G023082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P04AtanDown ^ 2) 5 q11EdgeS000G023082P04AtanP5 q11EdgeS000G023082P04AtanP6 q11EdgeS000G023082P04AtanP5_exact hBridge19
def q11EdgeS000G023082P04AtanSeries : QI := ⟨((428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Rat) / (5005 * 2 ^ 520)), ((428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G023082P04AtanShifted : QI := ⟨((428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Rat) / (5005 * 2 ^ 520)), ((428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G023082P04AtanPositive : QI := ⟨((506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673 : Rat) / (95462799072265625 * 2 ^ 520)), ((506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G023082P04AtanValue : QI := ⟨((424927031163 : Rat) / 274877906944), ((849854062327 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0ff9f00b58ca9d1a : q11EdgeS000G023082P04AtanSeries.lo = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e96e95f05791946 : q11EdgeS000G023082P04AtanSeries.hi = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanSeries_exact : atser q11EdgeS000G023082P04AtanRatio = q11EdgeS000G023082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P04AtanRatio q11EdgeS000G023082P04AtanDown q11EdgeS000G023082P04AtanUp q11EdgeS000G023082P04AtanH0 q11EdgeS000G023082P04AtanP6 q11EdgeS000G023082P04AtanSeries
    q11EdgeS000G023082P04AtanDown_exact q11EdgeS000G023082P04AtanUp_exact q11EdgeS000G023082P04AtanH0_exact q11EdgeS000G023082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04AtanDown = N3.frac (27406375299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P04AtanUp = N3.frac (6851593825) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G023082P04AtanH0 = N3.frac (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44dd91db89b8877e
  have hBridge7 : q11EdgeS000G023082P04AtanP6 = N3.frac (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eec8fda8a083b13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27406375299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27406375299 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27406375299 : Int) * (993960386921526097269674539713732442679134363580602390992164590427518945497914869399527517625072498591496362324715485446117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27240851396310595483595479646979631348136361404737506564027999733635207077748581332716021921310574068482198195864436697533254944263983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanH0) = N3.frac (27240851396310595483595479646979631348136361404737506564027999733635207077748581332716021921310574068482198195864436697533254944263983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27406375299 : Int) * (179563973505610303918512032376611241802950535076172415995341401163317219166662612328058409832424867914586856748292763389436401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) = N3.frac (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) / (13 : Rat)) = N3.frac (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27240851396310595483595479646979631348136361404737506564027999733635207077748581332716021921310574068482198195864436697533254944263983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanH0) - ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) / (13 : Rat))) = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27240851396310595483595479646979631348136361404737506564027999733635207077748581332716021921310574068482198195864436697533254944263983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4921197648074448671232191072960646602674099769830444785199877075914386900270591582774512887860587629287670872576462250976701297897858899 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (428118191816706329061981947481732391551799626408515099934180934600362413889126390487267630927912837494218281728196736590051483532991611024969243785578533643219 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanH0) + ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) / (13 : Rat))) = N3.frac (428118191816706329061981947481732391551799626408515099934180934600362413889126390487267630927912837494218281728196736590051483532991611024969243785578533643219) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6851593825 : Int) * 1099511627776 - (27406375299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082P04AtanUp - q11EdgeS000G023082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((428118191816706329061981947481732391551799626408515099934180934600362413889126390487267630927912837494218281728196736590051483532991611024969243785578533643219 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanH0) + ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P04AtanUp - q11EdgeS000G023082P04AtanDown)) = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P04AtanSeries.lo = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff9f00b58ca9d1a
  have hBridge52 : q11EdgeS000G023082P04AtanSeries.hi = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e96e95f05791946
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanH0) - ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) / (13 : Rat))) = q11EdgeS000G023082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanH0) + ((q11EdgeS000G023082P04AtanDown * q11EdgeS000G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P04AtanUp - q11EdgeS000G023082P04AtanDown)) = q11EdgeS000G023082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fce8e95ad188eb6a : q11EdgeS000G023082P04AtanShifted.lo = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d571069cb98f5e3a : q11EdgeS000G023082P04AtanShifted.hi = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanShifted_exact : atanS q11EdgeS000G023082P04AtanReduced = q11EdgeS000G023082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P04AtanReduced q11EdgeS000G023082P04AtanRatio q11EdgeS000G023082P04AtanIndex q11EdgeS000G023082P04AtanSeries q11EdgeS000G023082P04AtanShifted
    q11EdgeS000G023082P04AtanIndex_exact q11EdgeS000G023082P04AtanRatio_exact q11EdgeS000G023082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04AtanSeries.lo = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff9f00b58ca9d1a
  have hBridge5 : q11EdgeS000G023082P04AtanSeries.hi = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e96e95f05791946
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P04AtanSeries.lo) = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P04AtanSeries.hi) = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P04AtanShifted.lo = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce8e95ad188eb6a
  have hBridge17 : q11EdgeS000G023082P04AtanShifted.hi = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d571069cb98f5e3a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P04AtanSeries.lo) = q11EdgeS000G023082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P04AtanSeries.hi) = q11EdgeS000G023082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91b4e2b25d7b9e8e : q11EdgeS000G023082P04AtanPositive.lo = N3.frac (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb37887940930386 : q11EdgeS000G023082P04AtanPositive.hi = N3.frac (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P04AtanPositive_exact : atanP q11EdgeS000G023082P04AtanMagnitude = q11EdgeS000G023082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P04AtanMagnitude q11EdgeS000G023082P04AtanReduced q11EdgeS000G023082P04AtanShifted q11EdgeS000G023082P04AtanPositive
    q11EdgeS000G023082P04AtanReduced_exact q11EdgeS000G023082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04AtanMagnitude = N3.frac (2070134355837015588731) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (2070134355837015588731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018534283912015588730 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P04AtanShifted.lo = N3.frac (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce8e95ad188eb6a
  have hBridge24 : q11EdgeS000G023082P04AtanShifted.hi = N3.frac (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d571069cb98f5e3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (428118191832330680556313488599797285686914423768786833638219115210412494472051376040060557856614969540051059043851670380314123680583328143244081653536515974099 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P04AtanShifted.hi) = N3.frac (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (428118191816706329058192625292715066074950839282335402050121877777592971404522485138813553014704481975481906804544084115499976961107735091717183786197182290989 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P04AtanShifted.lo) = N3.frac (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P04AtanPositive.lo = N3.frac (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91b4e2b25d7b9e8e
  have hBridge46 : q11EdgeS000G023082P04AtanPositive.hi = N3.frac (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb37887940930386
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P04AtanShifted.hi) = q11EdgeS000G023082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P04AtanShifted.lo) = q11EdgeS000G023082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P04AtanValue_exact : atanI q11EdgeS000G023082P04AtanArgument = q11EdgeS000G023082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P04AtanArgument q11EdgeS000G023082P04AtanMagnitude q11EdgeS000G023082P04AtanPositive q11EdgeS000G023082P04AtanValue
    q11EdgeS000G023082P04AtanMagnitude_exact q11EdgeS000G023082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04AtanArgument = N3.frac (2070134355837015588731) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (2070134355837015588731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070134355837015588731 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P04AtanPositive.lo = N3.frac (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91b4e2b25d7b9e8e
  have hBridge10 : q11EdgeS000G023082P04AtanPositive.hi = N3.frac (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb37887940930386
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699708124652 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 292497023110409629598822531539019625995863953220379298741865035604119119904740932794345490692753423699483937955323016452877990933096191017869006459534473208901416527748661248 rfl
  have hInt13 : (506531470820386598721454480747493542464680437743071994189990192779619322035927909886035221696311179412978441161220514572610172664162933484070662844299004433812241939821343673 : Int) * 1099511627776 < ((1699708124652 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35169376739994171589497757113423049141021915588531486685412430342303873115366990149469845549069582431319819125845746655144656447146936826769179152162064391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P04AtanPositive.lo) = N3.frac (1699708124652) 1099511627776 := root129_rdn_cert (1699708124652 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699708124654 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 292497024991242559007338984800603120665751147281308216249798273952382144271732364133616525896787575854361911581257760172933899152143022064714921565331972287319828135344603135 rfl
  have hInt17 : (506531470820684609577778040394662016159876105357721907295367028538321841109463392577500716117777504389265380395822184578102718112766782843348700616328610074010278754110295111 : Int) * 1099511627776 ≤ (1699708124654 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35169374859161242180981303851839554471134721527602569177479191994040848748375558810198810345035430276441845499911002935088748228100105779923264046364565312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G023082P04AtanPositive.hi) = N3.frac (1699708124654) 1099511627776 := root129_rup_cert (1699708124654 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P04AtanValue.lo = N3.frac (424927031163) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G023082P04AtanValue.hi = N3.frac (849854062327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699708124652 : Int) * 274877906944 = (424927031163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P04AtanPositive.lo) = q11EdgeS000G023082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699708124654 : Int) * 549755813888 = (849854062327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P04AtanPositive.hi) = q11EdgeS000G023082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P04 : EV := ⟨⟨((-831907059429 : Rat) / 1099511627776), ((-831907058181 : Rat) / 1099511627776)⟩, ⟨((1109309645945 : Rat) / 2199023255552), ((1109309647451 : Rat) / 2199023255552)⟩, ⟨((424927031163 : Rat) / 274877906944), ((849854062327 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G023082P04AtU_exact : edge q11EdgeS000G023082P04U q11EdgeS000G023082Y = q11EdgeS000G023082P04 := by
  refine q11Edge082_exact q11EdgeS000G023082P04U q11EdgeS000G023082Y q11EdgeS000G023082P04LogArgument q11EdgeS000G023082P04AtanArgument q11EdgeS000G023082P04LogValue q11EdgeS000G023082P04AtanValue q11EdgeS000G023082P04
    q11EdgeS000G023082P04LogArgument_exact q11EdgeS000G023082P04AtanArgument_exact q11EdgeS000G023082P04LogValue_exact q11EdgeS000G023082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P04U = N3.frac (2070134355837015588731) (1250406181029753845000) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (1250406181029753845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250406181029753844999 rfl
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (2070134355837015588731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070134355837015588731 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P04LogValue.lo = N3.frac (1109309645945) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082P04LogValue.hi = N3.frac (1109309647451) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109309645945 : Int) * (2199023255552 : Int) = (1109309645945 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) = N3.frac (1109309645945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109309647451 : Int) * (2199023255552 : Int) = (1109309647451 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) = N3.frac (1109309647451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P04AtanValue.lo = N3.frac (424927031163) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G023082P04AtanValue.hi = N3.frac (849854062327) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109309645945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089713609607 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089713609607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070134355837015588731 : Int) * (-1089713609607 : Int) * (2749672270970392764009089597440000 : Int) = (-2255853581270616026978386202538717 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2255853581270616026978386202538717) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (424927031163 : Int) * (1074090730847809673441050624 : Int) = (68519579284023488746171875 : Int) * 250081236205950769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.lo) = N3.frac (68519579284023488746171875) (1074090730847809673441050624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255853581270616026978386202538717 : Int) * 1074090730847809673441050624 + (68519579284023488746171875 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-2080443458303515895788186202538717 : Int) * 2749672270970392764009089597440000 * 1074090730847809673441050624 := rfl
  have hBridge57 : ((q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.lo)) = N3.frac (-2080443458303515895788186202538717) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109309647451 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089713608101 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089713608101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070134355837015588731 : Int) * (-1089713608101 : Int) * (2749672270970392764009089597440000 : Int) = (-2255853578152993687087840725909831 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2255853578152993687087840725909831) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (849854062327 : Int) * (2148181461695619346882101248 : Int) = (137039158568208227717109375 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.hi) = N3.frac (137039158568208227717109375) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2255853578152993687087840725909831 : Int) * 2148181461695619346882101248 + (137039158568208227717109375 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-2080443455185687155609940725909831 : Int) * 2749672270970392764009089597440000 * 2148181461695619346882101248 := rfl
  have hBridge77 : ((q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.hi)) = N3.frac (-2080443455185687155609940725909831) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-831907059429 : Int) * 2749672270970392764009089597440000 ≤ (-2080443458303515895788186202538717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1210378586021877969775013929156608 rfl
  have hInt80 : (-2080443458303515895788186202538717 : Int) * 1099511627776 < ((-831907059429 : Int)+1) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539293684948514794234075668283391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.lo))) = N3.frac (-831907059429) 1099511627776 := root129_rdn_cert (-831907059429 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-831907058181 : Int)-1) * 2749672270970392764009089597440000 < (-2080443455185687155609940725909831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458009926120157642375696843014143 rfl
  have hInt84 : (-2080443455185687155609940725909831 : Int) * 1099511627776 ≤ (-831907058181 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2291662344850235121633392754425856 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.hi))) = N3.frac (-831907058181) 1099511627776 := root129_rup_cert (-831907058181 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P04.g.lo = N3.frac (-831907059429) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-831907059429 : Int) * 1099511627776 = (-831907059429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.lo))) = q11EdgeS000G023082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P04.g.hi = N3.frac (-831907058181) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-831907058181 : Int) * 1099511627776 = (-831907058181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P04AtanValue.hi))) = q11EdgeS000G023082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P04.l.lo = N3.frac (1109309645945) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109309645945 : Int) * 2199023255552 = (1109309645945 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.lo) = q11EdgeS000G023082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P04.l.hi = N3.frac (1109309647451) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109309647451 : Int) * 2199023255552 = (1109309647451 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P04LogValue.hi) = q11EdgeS000G023082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P04.a.lo = N3.frac (424927031163) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424927031163 : Int) * 274877906944 = (424927031163 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G023082P04AtanValue.lo = q11EdgeS000G023082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P04.a.hi = N3.frac (849854062327) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849854062327 : Int) * 549755813888 = (849854062327 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G023082P04AtanValue.hi = q11EdgeS000G023082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P04_exact : edge (q11EdgeS000G023082X - pinnedEdge 4) q11EdgeS000G023082Y = q11EdgeS000G023082P04 := by
  rw [q11EdgeS000G023082P04U_exact]
  exact q11EdgeS000G023082P04AtU_exact

end Li2Lean.P0.Q11Data
end
