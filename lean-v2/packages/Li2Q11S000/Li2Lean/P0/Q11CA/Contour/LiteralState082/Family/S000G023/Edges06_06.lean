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
def q11EdgeS000G023082P06U : Rat := ((1757532810579577127481 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082P06LogArgument : Rat := ((3091584147686412908488354949919127325405361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082P06AtanArgument : Rat := ((585844270193192375827 : Rat) / 17200023975000000000)
theorem q11EdgeS000G023082P06U_exact : q11EdgeS000G023082X - pinnedEdge 6 = q11EdgeS000G023082P06U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (32 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (1757532810579577127481 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 6) = N3.frac (1757532810579577127481) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P06U = N3.frac (1757532810579577127481) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757532810579577127481 : Int) * 1250406181029753845000 = (1757532810579577127481 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 6) = q11EdgeS000G023082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P06LogArgument_exact : q11EdgeS000G023082P06U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P06LogArgument := by
  have hBridge1 : q11EdgeS000G023082P06U = N3.frac (1757532810579577127481) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757532810579577127481 : Int) * (1757532810579577127481 : Int) * (1563515617557413544393917181292284025000000 : Int) = (3088921580263747735282729949919127325405361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082P06U * q11EdgeS000G023082P06U) = N3.frac (3088921580263747735282729949919127325405361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06U ^ 2) = (q11EdgeS000G023082P06U * q11EdgeS000G023082P06U) := pow_two q11EdgeS000G023082P06U
  have hBridge8 : (q11EdgeS000G023082P06U ^ 2) = N3.frac (3088921580263747735282729949919127325405361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3088921580263747735282729949919127325405361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (3091584147686412908488354949919127325405361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P06U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (3091584147686412908488354949919127325405361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P06LogArgument = N3.frac (3091584147686412908488354949919127325405361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3091584147686412908488354949919127325405361 : Int) * 1563515617557413544393917181292284025000000 = (3091584147686412908488354949919127325405361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P06U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P06AtanArgument_exact : q11EdgeS000G023082P06U / q11EdgeS000G023082Y = q11EdgeS000G023082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P06U = N3.frac (1757532810579577127481) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757532810579577127481 : Int) * 250081236205950769 * (17200023975000000000 : Int) = (585844270193192375827 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P06U / q11EdgeS000G023082Y) = N3.frac (585844270193192375827) (17200023975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P06AtanArgument = N3.frac (585844270193192375827) (17200023975000000000) := rfl
  have hInt10 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (585844270193192375827 : Int) * 17200023975000000000 = (585844270193192375827 : Int) * 17200023975000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P06U / q11EdgeS000G023082Y) = q11EdgeS000G023082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P06LogK : Int := 1
def q11EdgeS000G023082P06LogDown : Rat := ((135880986751 : Rat) / 137438953472)
def q11EdgeS000G023082P06LogUp : Rat := ((1087047894009 : Rat) / 1099511627776)
def q11EdgeS000G023082P06LogY : Rat := ((-1557966721 : Rat) / 273319940223)
theorem q11EdgeS000G023082P06LogK_exact : logRed q11EdgeS000G023082P06LogArgument = q11EdgeS000G023082P06LogK := by
  have hBridge1 : q11EdgeS000G023082P06LogArgument = N3.frac (3091584147686412908488354949919127325405361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-659855906988814485523277427104251794771759 : Int) * 3091584147686412908488354949919127325405361 + (1304751956997288226742656721391935765005246 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P06LogArgument.num = (3091584147686412908488354949919127325405361 : Int) ∧ q11EdgeS000G023082P06LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-659855906988814485523277427104251794771759) (1304751956997288226742656721391935765005246) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3091584147686412908488354949919127325405361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3091584147686412908488354949919127325405361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3091584147686412908488354949919127325405361 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3091584147686412908488354949919127325405361 : Int) * 1 * (3127031235114827088787834362584568050000000 : Int) = (3091584147686412908488354949919127325405361 : Int) * 1563515617557413544393917181292284025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P06LogArgument / pow2z (1 : Int)) = N3.frac (3091584147686412908488354949919127325405361) (3127031235114827088787834362584568050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3127031235114827088787834362584568050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127031235114827088787834362584568049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3091584147686412908488354949919127325405361 : Int) * 3 ≤ (4 : Int) * 3127031235114827088787834362584568050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3233372497400069629686272600580890223783917 rfl
  have hBridge42 : (q11EdgeS000G023082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3127031235114827088787834362584568050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127031235114827088787834362584568049999999 rfl
  have hInt45 : (2 : Int) * 3127031235114827088787834362584568050000000 ≤ (3091584147686412908488354949919127325405361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3020689972829584547889396124588245876216083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3091584147686412908488354949919127325405361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G023082P06LogDown_exact : rdn (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK) = q11EdgeS000G023082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogArgument = N3.frac (3091584147686412908488354949919127325405361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127031235114827088787834362584568050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3091584147686412908488354949919127325405361 : Int) * 1 * (3127031235114827088787834362584568050000000 : Int) = (3091584147686412908488354949919127325405361 : Int) * 1563515617557413544393917181292284025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK) = N3.frac (3091584147686412908488354949919127325405361) (3127031235114827088787834362584568050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127031235114827088787834362584568050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087047894008 : Int) * 3127031235114827088787834362584568050000000 ≤ (3091584147686412908488354949919127325405361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357556488604705147356874560986467746907136 rfl
  have hInt18 : (3091584147686412908488354949919127325405361 : Int) * 1099511627776 < ((1087047894008 : Int)+1) * 3127031235114827088787834362584568050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2769474746510121941430959801598100303092863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK)) = N3.frac (1087047894008) 1099511627776 := root129_rdn_cert (1087047894008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P06LogDown = N3.frac (135880986751) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087047894008 : Int) * 137438953472 = (135880986751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK)) = q11EdgeS000G023082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P06LogUp_exact : rup (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK) = q11EdgeS000G023082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogArgument = N3.frac (3091584147686412908488354949919127325405361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127031235114827088787834362584568050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3091584147686412908488354949919127325405361 : Int) * 1 * (3127031235114827088787834362584568050000000 : Int) = (3091584147686412908488354949919127325405361 : Int) * 1563515617557413544393917181292284025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK) = N3.frac (3091584147686412908488354949919127325405361) (3127031235114827088787834362584568050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127031235114827088787834362584568050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087047894009 : Int)-1) * 3127031235114827088787834362584568050000000 < (3091584147686412908488354949919127325405361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357556488604705147356874560986467746907135 rfl
  have hInt18 : (3091584147686412908488354949919127325405361 : Int) * 1099511627776 ≤ (1087047894009 : Int) * 3127031235114827088787834362584568050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2769474746510121941430959801598100303092864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK)) = N3.frac (1087047894009) 1099511627776 := root129_rup_cert (1087047894009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P06LogUp = N3.frac (1087047894009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087047894009 : Int) * 1099511627776 = (1087047894009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P06LogArgument / pow2z q11EdgeS000G023082P06LogK)) = q11EdgeS000G023082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P06LogY_exact : logCoordinate q11EdgeS000G023082P06LogDown = q11EdgeS000G023082P06LogY := by
  have hBridge1 : q11EdgeS000G023082P06LogDown = N3.frac (135880986751) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((135880986751 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-1557966721 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P06LogDown - (1 : Rat)) = N3.frac (-1557966721) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((135880986751 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (273319940223 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P06LogDown + (1 : Rat)) = N3.frac (273319940223) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1557966721 : Int) * 137438953472 * (273319940223 : Int) = (-1557966721 : Int) * 137438953472 * (273319940223 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P06LogDown - (1 : Rat)) / (q11EdgeS000G023082P06LogDown + (1 : Rat))) = N3.frac (-1557966721) (273319940223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P06LogDown = ((q11EdgeS000G023082P06LogDown - (1 : Rat)) / (q11EdgeS000G023082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P06LogDown = N3.frac (-1557966721) (273319940223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt23 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1557966721 : Int) * 273319940223 = (-1557966721 : Int) * 273319940223 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P06LogDown = q11EdgeS000G023082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P06LogH0 : Rat := ((895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228 : Rat) / 895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865)
def q11EdgeS000G023082P06LogH1 : Rat := ((3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243 : Rat) / 11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185)
def q11EdgeS000G023082P06LogH2 : Rat := ((32101749908038927004944851600148747128344273437848930391056384725599328 : Rat) / 160505024377107715617858292713820944947950143990668324095044626915483265)
def q11EdgeS000G023082P06LogH3 : Rat := ((61388769571589794723844004272657890337292622135 : Rat) / 429710527327123015548846392277479376679540794957)
def q11EdgeS000G023082P06LogH4 : Rat := ((91307059144586768623732 : Rat) / 821741686958547226187019)
def q11EdgeS000G023082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P06LogP1 : Rat := ((2427260303743491841 : Rat) / 74703789723504293289729)
def q11EdgeS000G023082P06LogP2 : Rat := ((5891592582128948272080155763633569281 : Rat) / 5580656199053545656478524575032199697136893441)
def q11EdgeS000G023082P06LogP3 : Rat := ((14300428800431214383269600769327057662242235417131736321 : Rat) / 416896167213266793812618942113820636228441932443294348298817212767489)
def q11EdgeS000G023082P06LogP4 : Rat := ((34710863153796848090514954469728622162674550430398145491665242839826856961 : Rat) / 31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481)
def q11EdgeS000G023082P06LogP5 : Rat := ((84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201 : Rat) / 2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649)
def q11EdgeS000G023082P06LogP6 : Rat := ((204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041 : Rat) / 173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121)
theorem q11EdgeS000G023082P06LogH6_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 6 0 = q11EdgeS000G023082P06LogH6 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P06LogH5_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 5 1 = q11EdgeS000G023082P06LogH5 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427260303743491841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74703789723504293289729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH6)) = q11EdgeS000G023082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 5 0 q11EdgeS000G023082P06LogH6 q11EdgeS000G023082P06LogH5 q11EdgeS000G023082P06LogH6_exact hBridge32
theorem q11EdgeS000G023082P06LogH4_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 4 2 = q11EdgeS000G023082P06LogH4 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH4 = N3.frac (91307059144586768623732) (821741686958547226187019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (821741686958547226187019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427260303743491841 : Int) * (1 : Int) * (821741686958547226187019 : Int) = (2427260303743491841 : Int) * 74703789723504293289729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH5) = N3.frac (2427260303743491841) (821741686958547226187019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (821741686958547226187019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (821741686958547226187019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 821741686958547226187019 + (2427260303743491841 : Int) * 9) * (821741686958547226187019 : Int) = (91307059144586768623732 : Int) * 9 * 821741686958547226187019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH5)) = N3.frac (91307059144586768623732) (821741686958547226187019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (821741686958547226187019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (821741686958547226187019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91307059144586768623732 : Int) * 821741686958547226187019 = (91307059144586768623732 : Int) * 821741686958547226187019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH5)) = q11EdgeS000G023082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 4 1 q11EdgeS000G023082P06LogH5 q11EdgeS000G023082P06LogH4 q11EdgeS000G023082P06LogH5_exact hBridge32
theorem q11EdgeS000G023082P06LogH3_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 3 3 = q11EdgeS000G023082P06LogH3 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH3 = N3.frac (61388769571589794723844004272657890337292622135) (429710527327123015548846392277479376679540794957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P06LogH4 = N3.frac (91307059144586768623732) (821741686958547226187019) := rfl
  have hInt19 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (821741686958547226187019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61387218189589002221263770325354196668505827851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427260303743491841 : Int) * (91307059144586768623732 : Int) * (61387218189589002221263770325354196668505827851 : Int) = (221626000113214654319135329099095540970612 : Int) * 74703789723504293289729 * 821741686958547226187019 := rfl
  have hBridge23 : ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH4) = N3.frac (221626000113214654319135329099095540970612) (61387218189589002221263770325354196668505827851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61387218189589002221263770325354196668505827851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429710527327123015548846392277479376679540794957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61387218189589002221263770325354196668505827851 + (221626000113214654319135329099095540970612 : Int) * 7) * (429710527327123015548846392277479376679540794957 : Int) = (61388769571589794723844004272657890337292622135 : Int) * 7 * 61387218189589002221263770325354196668505827851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH4)) = N3.frac (61388769571589794723844004272657890337292622135) (429710527327123015548846392277479376679540794957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429710527327123015548846392277479376679540794957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429710527327123015548846392277479376679540794957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61388769571589794723844004272657890337292622135 : Int) * 429710527327123015548846392277479376679540794957 = (61388769571589794723844004272657890337292622135 : Int) * 429710527327123015548846392277479376679540794957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH4)) = q11EdgeS000G023082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 3 2 q11EdgeS000G023082P06LogH4 q11EdgeS000G023082P06LogH3 q11EdgeS000G023082P06LogH4_exact hBridge32
theorem q11EdgeS000G023082P06LogH2_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 2 4 = q11EdgeS000G023082P06LogH2 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH2 = N3.frac (32101749908038927004944851600148747128344273437848930391056384725599328) (160505024377107715617858292713820944947950143990668324095044626915483265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P06LogH3 = N3.frac (61388769571589794723844004272657890337292622135) (429710527327123015548846392277479376679540794957) := rfl
  have hInt19 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429710527327123015548846392277479376679540794957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32101004875421543123571658542764188989590028798133664819008925383096653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427260303743491841 : Int) * (61388769571589794723844004272657890337292622135 : Int) * (32101004875421543123571658542764188989590028798133664819008925383096653 : Int) = (149006523476776274638611476911627750848927943053114409491868500535 : Int) * 74703789723504293289729 * 429710527327123015548846392277479376679540794957 := rfl
  have hBridge23 : ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH3) = N3.frac (149006523476776274638611476911627750848927943053114409491868500535) (32101004875421543123571658542764188989590028798133664819008925383096653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32101004875421543123571658542764188989590028798133664819008925383096653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160505024377107715617858292713820944947950143990668324095044626915483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32101004875421543123571658542764188989590028798133664819008925383096653 + (149006523476776274638611476911627750848927943053114409491868500535 : Int) * 5) * (160505024377107715617858292713820944947950143990668324095044626915483265 : Int) = (32101749908038927004944851600148747128344273437848930391056384725599328 : Int) * 5 * 32101004875421543123571658542764188989590028798133664819008925383096653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH3)) = N3.frac (32101749908038927004944851600148747128344273437848930391056384725599328) (160505024377107715617858292713820944947950143990668324095044626915483265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160505024377107715617858292713820944947950143990668324095044626915483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160505024377107715617858292713820944947950143990668324095044626915483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32101749908038927004944851600148747128344273437848930391056384725599328 : Int) * 160505024377107715617858292713820944947950143990668324095044626915483265 = (32101749908038927004944851600148747128344273437848930391056384725599328 : Int) * 160505024377107715617858292713820944947950143990668324095044626915483265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH3)) = q11EdgeS000G023082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 2 3 q11EdgeS000G023082P06LogH3 q11EdgeS000G023082P06LogH2 q11EdgeS000G023082P06LogH3_exact hBridge32
theorem q11EdgeS000G023082P06LogH1_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 1 5 = q11EdgeS000G023082P06LogH1 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH1 = N3.frac (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243) (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P06LogH2 = N3.frac (32101749908038927004944851600148747128344273437848930391056384725599328) (160505024377107715617858292713820944947950143990668324095044626915483265) := rfl
  have hInt19 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160505024377107715617858292713820944947950143990668324095044626915483265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427260303743491841 : Int) * (32101749908038927004944851600148747128344273437848930391056384725599328 : Int) * (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) = (77919303232484177236266765531838146619481688909364193589335129215470158152316508203082848 : Int) * 74703789723504293289729 * 160505024377107715617858292713820944947950143990668324095044626915483265 := rfl
  have hBridge23 : ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH2) = N3.frac (77919303232484177236266765531838146619481688909364193589335129215470158152316508203082848) (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 + (77919303232484177236266765531838146619481688909364193589335129215470158152316508203082848 : Int) * 3) * (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) = (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243 : Int) * 3 * 11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH2)) = N3.frac (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243) (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243 : Int) * 11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 = (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243 : Int) * 11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH2)) = q11EdgeS000G023082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 1 4 q11EdgeS000G023082P06LogH2 q11EdgeS000G023082P06LogH1 q11EdgeS000G023082P06LogH2_exact hBridge32
theorem q11EdgeS000G023082P06LogH0_exact : hsum (q11EdgeS000G023082P06LogY ^ 2) 0 6 = q11EdgeS000G023082P06LogH0 := by
  have hBridge1 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt2 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge6 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge8 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P06LogH0 = N3.frac (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228) (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P06LogH1 = N3.frac (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243) (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185) := rfl
  have hInt19 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2427260303743491841 : Int) * (3996855782847694300576747570596258783986227125702150610267309816739366514578072352759101711243 : Int) * (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) = (9701409381493826335070217841101002399739711111976962502361495711660584915967750043211384457423568647427308468363 : Int) * 74703789723504293289729 * 11990333590633385449198533911492180837518822932039723738221161444830453133259760108752695885185 := rfl
  have hBridge23 : ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH1) = N3.frac (9701409381493826335070217841101002399739711111976962502361495711660584915967750043211384457423568647427308468363) (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 + (9701409381493826335070217841101002399739711111976962502361495711660584915967750043211384457423568647427308468363 : Int) * 1) * (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) = (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228 : Int) * 1 * 895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH1)) = N3.frac (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228) (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228 : Int) * 895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 = (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228 : Int) * 895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P06LogY ^ 2) * q11EdgeS000G023082P06LogH1)) = q11EdgeS000G023082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 0 5 q11EdgeS000G023082P06LogH1 q11EdgeS000G023082P06LogH0 q11EdgeS000G023082P06LogH1_exact hBridge32
theorem q11EdgeS000G023082P06LogP0_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P06LogP0 := by
  have hBridge1 : q11EdgeS000G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P06LogP1_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P06LogP1 := by
  have hBridge1 : q11EdgeS000G023082P06LogP1 = N3.frac (2427260303743491841) (74703789723504293289729) := rfl
  have hBridge2 : q11EdgeS000G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt4 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge8 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge10 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2427260303743491841 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 1 * 74703789723504293289729 := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogP0 * (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2427260303743491841 : Int) * 74703789723504293289729 = (2427260303743491841 : Int) * 74703789723504293289729 := rfl
  have hBridge19 : (q11EdgeS000G023082P06LogP0 * (q11EdgeS000G023082P06LogY ^ 2)) = q11EdgeS000G023082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 0 q11EdgeS000G023082P06LogP0 q11EdgeS000G023082P06LogP1 q11EdgeS000G023082P06LogP0_exact hBridge19
theorem q11EdgeS000G023082P06LogP2_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P06LogP2 := by
  have hBridge1 : q11EdgeS000G023082P06LogP2 = N3.frac (5891592582128948272080155763633569281) (5580656199053545656478524575032199697136893441) := rfl
  have hBridge2 : q11EdgeS000G023082P06LogP1 = N3.frac (2427260303743491841) (74703789723504293289729) := rfl
  have hBridge3 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt4 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge8 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge10 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge9.trans hBridge8
  have hInt11 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5580656199053545656478524575032199697136893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2427260303743491841 : Int) * (2427260303743491841 : Int) * (5580656199053545656478524575032199697136893441 : Int) = (5891592582128948272080155763633569281 : Int) * 74703789723504293289729 * 74703789723504293289729 := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogP1 * (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (5891592582128948272080155763633569281) (5580656199053545656478524575032199697136893441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5580656199053545656478524575032199697136893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5580656199053545656478524575032199697136893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5891592582128948272080155763633569281 : Int) * 5580656199053545656478524575032199697136893441 = (5891592582128948272080155763633569281 : Int) * 5580656199053545656478524575032199697136893441 := rfl
  have hBridge19 : (q11EdgeS000G023082P06LogP1 * (q11EdgeS000G023082P06LogY ^ 2)) = q11EdgeS000G023082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 1 q11EdgeS000G023082P06LogP1 q11EdgeS000G023082P06LogP2 q11EdgeS000G023082P06LogP1_exact hBridge19
theorem q11EdgeS000G023082P06LogP3_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P06LogP3 := by
  have hBridge1 : q11EdgeS000G023082P06LogP3 = N3.frac (14300428800431214383269600769327057662242235417131736321) (416896167213266793812618942113820636228441932443294348298817212767489) := rfl
  have hBridge2 : q11EdgeS000G023082P06LogP2 = N3.frac (5891592582128948272080155763633569281) (5580656199053545656478524575032199697136893441) := rfl
  have hBridge3 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt4 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge8 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge10 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge9.trans hBridge8
  have hInt11 : (5580656199053545656478524575032199697136893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (416896167213266793812618942113820636228441932443294348298817212767489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5891592582128948272080155763633569281 : Int) * (2427260303743491841 : Int) * (416896167213266793812618942113820636228441932443294348298817212767489 : Int) = (14300428800431214383269600769327057662242235417131736321 : Int) * 5580656199053545656478524575032199697136893441 * 74703789723504293289729 := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogP2 * (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (14300428800431214383269600769327057662242235417131736321) (416896167213266793812618942113820636228441932443294348298817212767489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (416896167213266793812618942113820636228441932443294348298817212767489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (416896167213266793812618942113820636228441932443294348298817212767489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14300428800431214383269600769327057662242235417131736321 : Int) * 416896167213266793812618942113820636228441932443294348298817212767489 = (14300428800431214383269600769327057662242235417131736321 : Int) * 416896167213266793812618942113820636228441932443294348298817212767489 := rfl
  have hBridge19 : (q11EdgeS000G023082P06LogP2 * (q11EdgeS000G023082P06LogY ^ 2)) = q11EdgeS000G023082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 2 q11EdgeS000G023082P06LogP2 q11EdgeS000G023082P06LogP3 q11EdgeS000G023082P06LogP2_exact hBridge19
theorem q11EdgeS000G023082P06LogP4_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P06LogP4 := by
  have hBridge1 : q11EdgeS000G023082P06LogP4 = N3.frac (34710863153796848090514954469728622162674550430398145491665242839826856961) (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481) := rfl
  have hBridge2 : q11EdgeS000G023082P06LogP3 = N3.frac (14300428800431214383269600769327057662242235417131736321) (416896167213266793812618942113820636228441932443294348298817212767489) := rfl
  have hBridge3 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt4 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge8 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge10 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge9.trans hBridge8
  have hInt11 : (416896167213266793812618942113820636228441932443294348298817212767489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14300428800431214383269600769327057662242235417131736321 : Int) * (2427260303743491841 : Int) * (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 : Int) = (34710863153796848090514954469728622162674550430398145491665242839826856961 : Int) * 416896167213266793812618942113820636228441932443294348298817212767489 * 74703789723504293289729 := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogP3 * (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (34710863153796848090514954469728622162674550430398145491665242839826856961) (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34710863153796848090514954469728622162674550430398145491665242839826856961 : Int) * 31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 = (34710863153796848090514954469728622162674550430398145491665242839826856961 : Int) * 31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 := rfl
  have hBridge19 : (q11EdgeS000G023082P06LogP3 * (q11EdgeS000G023082P06LogY ^ 2)) = q11EdgeS000G023082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 3 q11EdgeS000G023082P06LogP3 q11EdgeS000G023082P06LogP4 q11EdgeS000G023082P06LogP3_exact hBridge19
theorem q11EdgeS000G023082P06LogP5_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P06LogP5 := by
  have hBridge1 : q11EdgeS000G023082P06LogP5 = N3.frac (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201) (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649) := rfl
  have hBridge2 : q11EdgeS000G023082P06LogP4 = N3.frac (34710863153796848090514954469728622162674550430398145491665242839826856961) (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481) := rfl
  have hBridge3 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt4 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge8 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge10 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge9.trans hBridge8
  have hInt11 : (31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34710863153796848090514954469728622162674550430398145491665242839826856961 : Int) * (2427260303743491841 : Int) * (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 : Int) = (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201 : Int) * 31143723612034767400515672497382287889659280342960321397977042713845332813661714568188820481 * 74703789723504293289729 := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogP4 * (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201) (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201 : Int) * 2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 = (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201 : Int) * 2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 := rfl
  have hBridge19 : (q11EdgeS000G023082P06LogP4 * (q11EdgeS000G023082P06LogY ^ 2)) = q11EdgeS000G023082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 4 q11EdgeS000G023082P06LogP4 q11EdgeS000G023082P06LogP5 q11EdgeS000G023082P06LogP4_exact hBridge19
theorem q11EdgeS000G023082P06LogP6_exact : (q11EdgeS000G023082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P06LogP6 := by
  have hBridge1 : q11EdgeS000G023082P06LogP6 = N3.frac (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041) (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121) := rfl
  have hBridge2 : q11EdgeS000G023082P06LogP5 = N3.frac (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201) (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649) := rfl
  have hBridge3 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hInt4 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge8 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge10 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge9.trans hBridge8
  have hInt11 : (2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84252300241883716645543784539038997895075656630197286020081520864550758849389457186177555201 : Int) * (2427260303743491841 : Int) * (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 : Int) = (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041 : Int) * 2326554179920380866888061867358310076668483987956828008492060520320791998372520479617917727966150261736603702139649 * 74703789723504293289729 := rfl
  have hBridge15 : (q11EdgeS000G023082P06LogP5 * (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041) (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041 : Int) * 173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 = (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041 : Int) * 173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 := rfl
  have hBridge19 : (q11EdgeS000G023082P06LogP5 * (q11EdgeS000G023082P06LogY ^ 2)) = q11EdgeS000G023082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06LogY ^ 2) 5 q11EdgeS000G023082P06LogP5 q11EdgeS000G023082P06LogP6 q11EdgeS000G023082P06LogP5_exact hBridge19
def q11EdgeS000G023082P06LogPositive : QI := ⟨((749588470009 : Rat) / 1099511627776), ((749588470011 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P06LogPositive_exact : logPos q11EdgeS000G023082P06LogArgument q11EdgeS000G023082P06LogK = q11EdgeS000G023082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P06LogArgument q11EdgeS000G023082P06LogK q11EdgeS000G023082P06LogDown q11EdgeS000G023082P06LogUp q11EdgeS000G023082P06LogY q11EdgeS000G023082P06LogH0 q11EdgeS000G023082P06LogP6 q11EdgeS000G023082P06LogPositive
    q11EdgeS000G023082P06LogDown_exact q11EdgeS000G023082P06LogUp_exact q11EdgeS000G023082P06LogY_exact q11EdgeS000G023082P06LogH0_exact q11EdgeS000G023082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06LogDown = N3.frac (135880986751) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G023082P06LogUp = N3.frac (1087047894009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P06LogY = N3.frac (-1557966721) (273319940223) := rfl
  have hBridge7 : q11EdgeS000G023082P06LogH0 = N3.frac (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228) (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865) := rfl
  have hBridge8 : q11EdgeS000G023082P06LogP6 = N3.frac (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041) (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (135880986751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135880986750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (273319940223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273319940222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1557966721 : Int) * 1 < (0 : Int) * 273319940223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1557966720 rfl
  have hBridge16 : q11EdgeS000G023082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082P06LogY) = N3.frac (1557966721) (273319940223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1557966721) (273319940223))
  have hInt18 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1557966721 : Int) * (895733060678728127578238889150790480519766075074490760231945661819216579958336352402941536651425274337239852632233228 : Int) * (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) = (-1395522299436932095373538513084939519493394327670844200463361582194659749866523603568311296611522354635715021395963621134405388 : Int) * 273319940223 * 895723359269346633751903818932949379517366335363378783269443300323504919373420384652898325266967850768592425323764865 := rfl
  have hBridge22 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0) = N3.frac (-1395522299436932095373538513084939519493394327670844200463361582194659749866523603568311296611522354635715021395963621134405388) (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1395522299436932095373538513084939519493394327670844200463361582194659749866523603568311296611522354635715021395963621134405388 : Int) * (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) = (-2791044598873864190747077026169879038986788655341688400926723164389319499733047207136622593223044709271430042791927242268810776 : Int) * 1 * 244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) = N3.frac (-2791044598873864190747077026169879038986788655341688400926723164389319499733047207136622593223044709271430042791927242268810776) (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47503665469900565185067443064789883824297755866855916006058257634001989297196840458225822145244024644440332665203591581828236984090611372123519161983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1557966721 : Int) * (204502263876202541171151619856712206172655141435941548197149972794664269801313740549606469298320316172270615041 : Int) * (47503665469900565185067443064789883824297755866855916006058257634001989297196840458225822145244024644440332665203591581828236984090611372123519161983 : Int) = (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * 273319940223 * 173802414237112106823203031740807523029961437248868543947289657438664722699612063782146051699797150238601574996670350350474791030375365121 := rfl
  have hBridge32 : ((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) = N3.frac (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561) (47503665469900565185067443064789883824297755866855916006058257634001989297196840458225822145244024644440332665203591581828236984090611372123519161983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (273319940223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1557966721 : Int) * (-1557966721 : Int) * (74703789723504293289729 : Int) = (2427260303743491841 : Int) * 273319940223 * 273319940223 := rfl
  have hBridge37 : (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) = N3.frac (2427260303743491841) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082P06LogY ^ 2) = (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogY) := pow_two q11EdgeS000G023082P06LogY
  have hBridge39 : (q11EdgeS000G023082P06LogY ^ 2) = N3.frac (2427260303743491841) (74703789723504293289729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74703789723504293289729 - (2427260303743491841 : Int) * 1) * (74703789723504293289729 : Int) = (74701362463200549797888 : Int) * 1 * 74703789723504293289729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2)) = N3.frac (74701362463200549797888) (74703789723504293289729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (47503665469900565185067443064789883824297755866855916006058257634001989297196840458225822145244024644440332665203591581828236984090611372123519161983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74703789723504293289729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (47502121990488019108062646868518914603387733708086803665882799588388037548337268179893347104650263477822093586898829652234367347994212729422742552576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74701362463200549797888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * 74703789723504293289729 * (47502121990488019108062646868518914603387733708086803665882799588388037548337268179893347104650263477822093586898829652234367347994212729422742552576 : Int) = (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * 47503665469900565185067443064789883824297755866855916006058257634001989297196840458225822145244024644440332665203591581828236984090611372123519161983 * (74701362463200549797888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))) = N3.frac (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561) (47502121990488019108062646868518914603387733708086803665882799588388037548337268179893347104650263477822093586898829652234367347994212729422742552576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (47502121990488019108062646868518914603387733708086803665882799588388037548337268179893347104650263477822093586898829652234367347994212729422742552576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * (23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 : Int) = (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * 1 * 47502121990488019108062646868518914603387733708086803665882799588388037548337268179893347104650263477822093586898829652234367347994212729422742552576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2)))) = N3.frac (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561) (23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G023082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G023082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G023082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087047894009 : Int) * 137438953472 - (135880986751 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G023082P06LogUp - q11EdgeS000G023082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087047894008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135880986751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1087047894008 : Int) = (1 : Int) * 1099511627776 * (135880986751 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082P06LogUp - q11EdgeS000G023082P06LogDown) / q11EdgeS000G023082P06LogDown) = N3.frac (1) (1087047894008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9144158483168943678302059522189891061152138738806709705682438920764697228054924124629469317645175719480753015478024708055115714488885950413877941370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2791044598873864190747077026169879038986788655341688400926723164389319499733047207136622593223044709271430042791927242268810776 : Int) * 23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 - (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * 244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895) * (9144158483168943678302059522189891061152138738806709705682438920764697228054924124629469317645175719480753015478024708055115714488885950413877941370880 : Int) = (-104247417115717356980317059715442051613761021324649364002650635744368392987191156368275226086822426388518338760629189807970690639725008927277277686529 : Int) * 244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 * 23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) = N3.frac (-104247417115717356980317059715442051613761021324649364002650635744368392987191156368275226086822426388518338760629189807970690639725008927277277686529) (9144158483168943678302059522189891061152138738806709705682438920764697228054924124629469317645175719480753015478024708055115714488885950413877941370880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9144158483168943678302059522189891061152138738806709705682438920764697228054924124629469317645175719480753015478024708055115714488885950413877941370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (872054909054655425863462402552594286074842332726164789741748706890554163747303402388522083057897159526896764323999853902350970696343035737407488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104247417115717356980317059715442051613761021324649364002650635744368392987191156368275226086822426388518338760629189807970690639725008927277277686529 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9144158483168943678302059522189891061152138738806709705682438920764697228054924124629469317645175719480753015478024708055115714488885950413877941370880) * (872054909054655425863462402552594286074842332726164789741748706890554163747303402388522083057897159526896764323999853902350970696343035737407488000000000000000000000 : Int) = (594520593079199034541101669398738974597169992839272959535808285637853164560669738897909801327854293033540006089825232541919172930509976385396988272764664574641073871 : Int) * 9144158483168943678302059522189891061152138738806709705682438920764697228054924124629469317645175719480753015478024708055115714488885950413877941370880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogK : Rat) * L2.lo)) = N3.frac (594520593079199034541101669398738974597169992839272959535808285637853164560669738897909801327854293033540006089825232541919172930509976385396988272764664574641073871) (872054909054655425863462402552594286074842332726164789741748706890554163747303402388522083057897159526896764323999853902350970696343035737407488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2791044598873864190747077026169879038986788655341688400926723164389319499733047207136622593223044709271430042791927242268810776 : Int) * 23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 + (318607721488284023000286588982000405691487490566745085392377204660142298718212089856315128813091273794595721240080050561 : Int) * 244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895) * (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 : Int) = (-34749139038572452326772353156704702022594107871476230162170107787307675083599146872048259499504285458498343190422180207296803272628767857471879584853 : Int) * 244819055011842574893336626003199140054771507371911260026510715346908201124989694148379836865664463488534466295342004323107664895 * 23751060995244009554031323434259457301693866854043401832941399794194018774168634089946673552325131738911046793449414826117183673997106364711371276288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) = N3.frac (-34749139038572452326772353156704702022594107871476230162170107787307675083599146872048259499504285458498343190422180207296803272628767857471879584853) (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087047894008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34749139038572452326772353156704702022594107871476230162170107787307675083599146872048259499504285458498343190422180207296803272628767857471879584853 : Int) * 1087047894008 + (1 : Int) * 3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960) * (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 : Int) = (-34749139035768479434203049818391871363920178543714717434396823065099633442509717489258869780292728203234759147775135930743981444087866423309340187733 : Int) * 3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 * 1087047894008 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogUp - q11EdgeS000G023082P06LogDown) / q11EdgeS000G023082P06LogDown)) = N3.frac (-34749139035768479434203049818391871363920178543714717434396823065099633442509717489258869780292728203234759147775135930743981444087866423309340187733) (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (290684969684885141954487467517531428691614110908721596580582902296851387915767800796174027685965719842298921441333284634116990232114345245802496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34749139035768479434203049818391871363920178543714717434396823065099633442509717489258869780292728203234759147775135930743981444087866423309340187733 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960) * (290684969684885141954487467517531428691614110908721596580582902296851387915767800796174027685965719842298921441333284634116990232114345245802496000000000000000000000 : Int) = (198173531026667085873812176693533470518503944693566320131391188128720963833778151326732953146157601598829141772314541756756270283723313787725597908936935906747254203 : Int) * 3048052827722981226100686507396630353717379579602236568560812973588232409351641374876489772548391906493584338492674902685038571496295316804625980456960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogUp - q11EdgeS000G023082P06LogDown) / q11EdgeS000G023082P06LogDown)) + ((q11EdgeS000G023082P06LogK : Rat) * L2.hi)) = N3.frac (198173531026667085873812176693533470518503944693566320131391188128720963833778151326732953146157601598829141772314541756756270283723313787725597908936935906747254203) (290684969684885141954487467517531428691614110908721596580582902296851387915767800796174027685965719842298921441333284634116990232114345245802496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (872054909054655425863462402552594286074842332726164789741748706890554163747303402388522083057897159526896764323999853902350970696343035737407488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749588470009 : Int) * 872054909054655425863462402552594286074842332726164789741748706890554163747303402388522083057897159526896764323999853902350970696343035737407488000000000000000000000 ≤ (594520593079199034541101669398738974597169992839272959535808285637853164560669738897909801327854293033540006089825232541919172930509976385396988272764664574641073871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746249322891235632224090108510774455580900974672958071299203990689169028453365519935088008023725206120988657720483771440890779489475273655431642238249782851871440896 rfl
  have hInt115 : (594520593079199034541101669398738974597169992839272959535808285637853164560669738897909801327854293033540006089825232541919172930509976385396988272764664574641073871 : Int) * 1099511627776 < ((749588470009 : Int)+1) * 872054909054655425863462402552594286074842332726164789741748706890554163747303402388522083057897159526896764323999853902350970696343035737407488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125805586163419793639372294041819830493941358053206718442544716201385135293937882453434075034171953405908106603516082461460191206867762081975845761750217148128559103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogK : Rat) * L2.lo))) = N3.frac (749588470009) 1099511627776 := root129_rdn_cert (749588470009 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (290684969684885141954487467517531428691614110908721596580582902296851387915767800796174027685965719842298921441333284634116990232114345245802496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749588470011 : Int)-1) * 290684969684885141954487467517531428691614110908721596580582902296851387915767800796174027685965719842298921441333284634116990232114345245802496000000000000000000000 < (198173531026667085873812176693533470518503944693566320131391188128720963833778151326732953146157601598829141772314541756756270283723313787725597908936935906747254203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252082672911679896610759177902341444905109816392658048170487653647652104093654062968860287867582801500438574671012029914531280568985934398967256557456010158987542527 rfl
  have hInt119 : (198173531026667085873812176693533470518503944693566320131391188128720963833778151326732953146157601598829141772314541756756270283723313787725597908936935906747254203 : Int) * 1099511627776 ≤ (749588470011 : Int) * 290684969684885141954487467517531428691614110908721596580582902296851387915767800796174027685965719842298921441333284634116990232114345245802496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38602296773205245343728289615189983786504294516063548410095248649199283822113737827313739818382918341860346770321254719585709663128410846835239442543989841012457472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogUp - q11EdgeS000G023082P06LogDown) / q11EdgeS000G023082P06LogDown)) + ((q11EdgeS000G023082P06LogK : Rat) * L2.hi))) = N3.frac (749588470011) 1099511627776 := root129_rup_cert (749588470011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082P06LogPositive.lo = N3.frac (749588470009) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G023082P06LogPositive.hi = N3.frac (749588470011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749588470009 : Int) * 1099511627776 = (749588470009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogK : Rat) * L2.lo))) = q11EdgeS000G023082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749588470011 : Int) * 1099511627776 = (749588470011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082P06LogY * q11EdgeS000G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P06LogY) * q11EdgeS000G023082P06LogP6) / ((1 : Rat) - (q11EdgeS000G023082P06LogY ^ 2))))) + ((q11EdgeS000G023082P06LogUp - q11EdgeS000G023082P06LogDown) / q11EdgeS000G023082P06LogDown)) + ((q11EdgeS000G023082P06LogK : Rat) * L2.hi))) = q11EdgeS000G023082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082P06LogValue : QI := ⟨((749588470009 : Rat) / 1099511627776), ((749588470011 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P06LogValue_exact : logI q11EdgeS000G023082P06LogArgument = q11EdgeS000G023082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P06LogArgument q11EdgeS000G023082P06LogK q11EdgeS000G023082P06LogPositive q11EdgeS000G023082P06LogValue q11EdgeS000G023082P06LogK_exact q11EdgeS000G023082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06LogArgument = N3.frac (3091584147686412908488354949919127325405361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (3091584147686412908488354949919127325405361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3091584147686412908488354949919127325405360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P06LogPositive.lo = N3.frac (749588470009) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082P06LogPositive.hi = N3.frac (749588470011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P06LogValue.lo = N3.frac (749588470009) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082P06LogValue.hi = N3.frac (749588470011) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749588470009 : Int) * 1099511627776 = (749588470009 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082P06LogPositive.lo = q11EdgeS000G023082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749588470011 : Int) * 1099511627776 = (749588470011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P06LogPositive.hi = q11EdgeS000G023082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P06AtanMagnitude : Rat := ((585844270193192375827 : Rat) / 17200023975000000000)
def q11EdgeS000G023082P06AtanReduced : Rat := ((17200023975000000000 : Rat) / 585844270193192375827)
def q11EdgeS000G023082P06AtanRatio : Rat := ((17200023975000000000 : Rat) / 585844270193192375827)
def q11EdgeS000G023082P06AtanDown : Rat := ((4035122327 : Rat) / 137438953472)
def q11EdgeS000G023082P06AtanUp : Rat := ((32280978617 : Rat) / 1099511627776)
def q11EdgeS000G023082P06AtanIndex : Nat := 0
theorem q11EdgeS000G023082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P06AtanArgument = q11EdgeS000G023082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P06AtanArgument = N3.frac (585844270193192375827) (17200023975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt5 : (0 : Int) * 17200023975000000000 ≤ (585844270193192375827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585844270193192375827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P06AtanMagnitude = N3.frac (585844270193192375827) (17200023975000000000) := rfl
  have hInt8 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585844270193192375827 : Int) * 17200023975000000000 = (585844270193192375827 : Int) * 17200023975000000000 := rfl
  have hBridge11 : q11EdgeS000G023082P06AtanArgument = q11EdgeS000G023082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P06AtanMagnitude = q11EdgeS000G023082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P06AtanMagnitude = N3.frac (585844270193192375827) (17200023975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt5 : (1 : Int) * 17200023975000000000 < (585844270193192375827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568644246218192375826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17200023975000000000 * (585844270193192375827 : Int) = (17200023975000000000 : Int) * 1 * (585844270193192375827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P06AtanMagnitude) = N3.frac (17200023975000000000) (585844270193192375827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P06AtanReduced = N3.frac (17200023975000000000) (585844270193192375827) := rfl
  have hInt14 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17200023975000000000 : Int) * 585844270193192375827 = (17200023975000000000 : Int) * 585844270193192375827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P06AtanMagnitude) = q11EdgeS000G023082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P06AtanIndex_exact : atIdx q11EdgeS000G023082P06AtanReduced = q11EdgeS000G023082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P06AtanReduced = N3.frac (17200023975000000000) (585844270193192375827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (585844270193192375827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585844270193192375826 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17200023975000000000 : Int) * 8 < (1 : Int) * 585844270193192375827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448244078393192375826 rfl
  have hBridge13 : q11EdgeS000G023082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P06AtanIndex]
theorem q11EdgeS000G023082P06AtanRatio_exact : (q11EdgeS000G023082P06AtanReduced - (q11EdgeS000G023082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P06AtanReduced * ((q11EdgeS000G023082P06AtanIndex : Rat) / 4)) = q11EdgeS000G023082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P06AtanReduced = N3.frac (17200023975000000000) (585844270193192375827) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17200023975000000000 : Int) * 1 - (0 : Int) * 585844270193192375827) * (585844270193192375827 : Int) = (17200023975000000000 : Int) * 585844270193192375827 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P06AtanReduced - ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (17200023975000000000) (585844270193192375827) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17200023975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 585844270193192375827 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P06AtanReduced * ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P06AtanReduced * ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17200023975000000000 : Int) * 1 * (585844270193192375827 : Int) = (17200023975000000000 : Int) * 585844270193192375827 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P06AtanReduced - ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P06AtanReduced * ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17200023975000000000) (585844270193192375827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P06AtanRatio = N3.frac (17200023975000000000) (585844270193192375827) := rfl
  have hInt35 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (585844270193192375827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17200023975000000000 : Int) * 585844270193192375827 = (17200023975000000000 : Int) * 585844270193192375827 := rfl
  have hBridge38 : ((q11EdgeS000G023082P06AtanReduced - ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P06AtanReduced * ((q11EdgeS000G023082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P06AtanDown_exact : rdn q11EdgeS000G023082P06AtanRatio = q11EdgeS000G023082P06AtanDown := by
  have hBridge1 : q11EdgeS000G023082P06AtanRatio = N3.frac (17200023975000000000) (585844270193192375827) := rfl
  have hInt2 : 0 < (585844270193192375827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32280978616 : Int) * 585844270193192375827 ≤ (17200023975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125906656754377684568 rfl
  have hInt4 : (17200023975000000000 : Int) * 1099511627776 < ((32280978616 : Int)+1) * 585844270193192375827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459937613438814691258 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P06AtanRatio) = N3.frac (32280978616) 1099511627776 := root129_rdn_cert (32280978616 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32280978616 : Int) * 137438953472 = (4035122327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P06AtanRatio) = q11EdgeS000G023082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P06AtanUp_exact : rup q11EdgeS000G023082P06AtanRatio = q11EdgeS000G023082P06AtanUp := by
  have hBridge1 : q11EdgeS000G023082P06AtanRatio = N3.frac (17200023975000000000) (585844270193192375827) := rfl
  have hInt2 : 0 < (585844270193192375827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32280978617 : Int)-1) * 585844270193192375827 < (17200023975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125906656754377684567 rfl
  have hInt4 : (17200023975000000000 : Int) * 1099511627776 ≤ (32280978617 : Int) * 585844270193192375827 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459937613438814691259 rfl
  have hBridge5 : (rup q11EdgeS000G023082P06AtanRatio) = N3.frac (32280978617) 1099511627776 := root129_rup_cert (32280978617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P06AtanUp = N3.frac (32280978617) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32280978617 : Int) * 1099511627776 = (32280978617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P06AtanRatio) = q11EdgeS000G023082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P06AtanH0 : Rat := ((8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G023082P06AtanH1 : Rat := ((146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G023082P06AtanH2 : Rat := ((4667936891439014450471337739093371568701752216578040971132227366134197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G023082P06AtanH3 : Rat := ((35300714799905426437455988830777848385293370655 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G023082P06AtanH4 : Rat := ((207637585336519704348263 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G023082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P06AtanP1 : Rat := ((16282212193853894929 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G023082P06AtanP2 : Rat := ((265110433925684466098738475143771915041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G023082P06AtanP3 : Rat := ((4316584339982676924937706270359935700313989679099128727089 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G023082P06AtanP4 : Rat := ((70283542176264709114512486574756720583500288780768170510626168504556522031681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G023082P06AtanP5 : Rat := ((1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G023082P06AtanP6 : Rat := ((18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G023082P06AtanH6_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 6 0 = q11EdgeS000G023082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P06AtanH5_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 5 1 = q11EdgeS000G023082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16282212193853894929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH6)) = q11EdgeS000G023082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P06AtanDown ^ 2) 5 0 q11EdgeS000G023082P06AtanH6 q11EdgeS000G023082P06AtanH5 q11EdgeS000G023082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc653d98bec0cdd1 : q11EdgeS000G023082P06AtanH4 = N3.frac (207637585336519704348263) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanH4_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 4 2 = q11EdgeS000G023082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH4 = N3.frac (207637585336519704348263) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bc653d98bec0cdd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16282212193853894929 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-16282212193853894929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH5) = N3.frac (-16282212193853894929) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-16282212193853894929 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207637585336519704348263 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH5)) = N3.frac (207637585336519704348263) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207637585336519704348263 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207637585336519704348263 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH5)) = q11EdgeS000G023082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P06AtanDown ^ 2) 4 1 q11EdgeS000G023082P06AtanH5 q11EdgeS000G023082P06AtanH4 q11EdgeS000G023082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2964464347fbd096 : q11EdgeS000G023082P06AtanH3 = N3.frac (35300714799905426437455988830777848385293370655) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanH3_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 3 3 = q11EdgeS000G023082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH3 = N3.frac (35300714799905426437455988830777848385293370655) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2964464347fbd096
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P06AtanH4 = N3.frac (207637585336519704348263) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bc653d98bec0cdd1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16282212193853894929 : Int) * (207637585336519704348263 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3380799223868659819512701871022320025658327 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH4) = N3.frac (-3380799223868659819512701871022320025658327) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3380799223868659819512701871022320025658327 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35300714799905426437455988830777848385293370655 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH4)) = N3.frac (35300714799905426437455988830777848385293370655) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35300714799905426437455988830777848385293370655 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35300714799905426437455988830777848385293370655 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH4)) = q11EdgeS000G023082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P06AtanDown ^ 2) 3 2 q11EdgeS000G023082P06AtanH4 q11EdgeS000G023082P06AtanH3 q11EdgeS000G023082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dbd7a3d27783c39e : q11EdgeS000G023082P06AtanH2 = N3.frac (4667936891439014450471337739093371568701752216578040971132227366134197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanH2_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 2 4 = q11EdgeS000G023082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH2 = N3.frac (4667936891439014450471337739093371568701752216578040971132227366134197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dbd7a3d27783c39e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P06AtanH3 = N3.frac (35300714799905426437455988830777848385293370655) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2964464347fbd096
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16282212193853894929 : Int) * (35300714799905426437455988830777848385293370655 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-574773728966778790944524946555889101176610925422642243794621908495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH3) = N3.frac (-574773728966778790944524946555889101176610925422642243794621908495) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-574773728966778790944524946555889101176610925422642243794621908495 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667936891439014450471337739093371568701752216578040971132227366134197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH3)) = N3.frac (4667936891439014450471337739093371568701752216578040971132227366134197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667936891439014450471337739093371568701752216578040971132227366134197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667936891439014450471337739093371568701752216578040971132227366134197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH3)) = q11EdgeS000G023082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P06AtanDown ^ 2) 2 3 q11EdgeS000G023082P06AtanH3 q11EdgeS000G023082P06AtanH2 q11EdgeS000G023082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0dabb2bb61610d09 : q11EdgeS000G023082P06AtanH1 = N3.frac (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanH1_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 1 5 = q11EdgeS000G023082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH1 = N3.frac (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0dabb2bb61610d09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P06AtanH2 = N3.frac (4667936891439014450471337739093371568701752216578040971132227366134197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dbd7a3d27783c39e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16282212193853894929 : Int) * (4667936891439014450471337739093371568701752216578040971132227366134197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-76004338973928766041859407884502344276653362161258956767373212354122542004081038151787013 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH2) = N3.frac (-76004338973928766041859407884502344276653362161258956767373212354122542004081038151787013) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-76004338973928766041859407884502344276653362161258956767373212354122542004081038151787013 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH2)) = N3.frac (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH2)) = q11EdgeS000G023082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P06AtanDown ^ 2) 1 4 q11EdgeS000G023082P06AtanH2 q11EdgeS000G023082P06AtanH1 q11EdgeS000G023082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06543366802af401 : q11EdgeS000G023082P06AtanH0 = N3.frac (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanH0_exact : hsum (-q11EdgeS000G023082P06AtanDown ^ 2) 0 6 = q11EdgeS000G023082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge8 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (-16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P06AtanH0 = N3.frac (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_06543366802af401
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P06AtanH1 = N3.frac (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0dabb2bb61610d09
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16282212193853894929 : Int) * (146972530202671785586461563724167483656626221305598514136029015475415277534661787439462211067 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2393037923427502406695326908559141111485524654826616013649616826906282316124668765233961184422479616448238979243 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH1) = N3.frac (-2393037923427502406695326908559141111485524654826616013649616826906282316124668765233961184422479616448238979243) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2393037923427502406695326908559141111485524654826616013649616826906282316124668765233961184422479616448238979243 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH1)) = N3.frac (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P06AtanDown ^ 2)) * q11EdgeS000G023082P06AtanH1)) = q11EdgeS000G023082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P06AtanDown ^ 2) 0 5 q11EdgeS000G023082P06AtanH1 q11EdgeS000G023082P06AtanH0 q11EdgeS000G023082P06AtanH1_exact hBridge33
theorem q11EdgeS000G023082P06AtanP0_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_887c8e486b2e193a : q11EdgeS000G023082P06AtanP1 = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanP1_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP1 = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_887c8e486b2e193a
  have hBridge2 : q11EdgeS000G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge10 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16282212193853894929 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06AtanP0 * (q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16282212193853894929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (16282212193853894929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P06AtanP0 * (q11EdgeS000G023082P06AtanDown ^ 2)) = q11EdgeS000G023082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06AtanDown ^ 2) 0 q11EdgeS000G023082P06AtanP0 q11EdgeS000G023082P06AtanP1 q11EdgeS000G023082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e35dbb86b1d84094 : q11EdgeS000G023082P06AtanP2 = N3.frac (265110433925684466098738475143771915041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanP2_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP2 = N3.frac (265110433925684466098738475143771915041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e35dbb86b1d84094
  have hBridge2 : q11EdgeS000G023082P06AtanP1 = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_887c8e486b2e193a
  have hBridge3 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge10 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16282212193853894929 : Int) * (16282212193853894929 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (265110433925684466098738475143771915041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06AtanP1 * (q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (265110433925684466098738475143771915041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265110433925684466098738475143771915041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (265110433925684466098738475143771915041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P06AtanP1 * (q11EdgeS000G023082P06AtanDown ^ 2)) = q11EdgeS000G023082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06AtanDown ^ 2) 1 q11EdgeS000G023082P06AtanP1 q11EdgeS000G023082P06AtanP2 q11EdgeS000G023082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82431090cfd32224 : q11EdgeS000G023082P06AtanP3 = N3.frac (4316584339982676924937706270359935700313989679099128727089) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanP3_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP3 = N3.frac (4316584339982676924937706270359935700313989679099128727089) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_82431090cfd32224
  have hBridge2 : q11EdgeS000G023082P06AtanP2 = N3.frac (265110433925684466098738475143771915041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e35dbb86b1d84094
  have hBridge3 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge10 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265110433925684466098738475143771915041 : Int) * (16282212193853894929 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4316584339982676924937706270359935700313989679099128727089 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06AtanP2 * (q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (4316584339982676924937706270359935700313989679099128727089) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4316584339982676924937706270359935700313989679099128727089 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4316584339982676924937706270359935700313989679099128727089 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P06AtanP2 * (q11EdgeS000G023082P06AtanDown ^ 2)) = q11EdgeS000G023082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06AtanDown ^ 2) 2 q11EdgeS000G023082P06AtanP2 q11EdgeS000G023082P06AtanP3 q11EdgeS000G023082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fff31d1a33b6d19f : q11EdgeS000G023082P06AtanP4 = N3.frac (70283542176264709114512486574756720583500288780768170510626168504556522031681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanP4_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP4 = N3.frac (70283542176264709114512486574756720583500288780768170510626168504556522031681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fff31d1a33b6d19f
  have hBridge2 : q11EdgeS000G023082P06AtanP3 = N3.frac (4316584339982676924937706270359935700313989679099128727089) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_82431090cfd32224
  have hBridge3 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge10 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4316584339982676924937706270359935700313989679099128727089 : Int) * (16282212193853894929 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (70283542176264709114512486574756720583500288780768170510626168504556522031681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06AtanP3 * (q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (70283542176264709114512486574756720583500288780768170510626168504556522031681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70283542176264709114512486574756720583500288780768170510626168504556522031681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (70283542176264709114512486574756720583500288780768170510626168504556522031681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P06AtanP3 * (q11EdgeS000G023082P06AtanDown ^ 2)) = q11EdgeS000G023082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06AtanDown ^ 2) 3 q11EdgeS000G023082P06AtanP3 q11EdgeS000G023082P06AtanP4 q11EdgeS000G023082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15998341467879b7 : q11EdgeS000G023082P06AtanP5 = N3.frac (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanP5_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP5 = N3.frac (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_15998341467879b7
  have hBridge2 : q11EdgeS000G023082P06AtanP4 = N3.frac (70283542176264709114512486574756720583500288780768170510626168504556522031681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fff31d1a33b6d19f
  have hBridge3 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge10 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70283542176264709114512486574756720583500288780768170510626168504556522031681 : Int) * (16282212193853894929 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06AtanP4 * (q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P06AtanP4 * (q11EdgeS000G023082P06AtanDown ^ 2)) = q11EdgeS000G023082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06AtanDown ^ 2) 4 q11EdgeS000G023082P06AtanP4 q11EdgeS000G023082P06AtanP5 q11EdgeS000G023082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_840a590ec565655f : q11EdgeS000G023082P06AtanP6 = N3.frac (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanP6_exact : (q11EdgeS000G023082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P06AtanP6 = N3.frac (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_840a590ec565655f
  have hBridge2 : q11EdgeS000G023082P06AtanP5 = N3.frac (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_15998341467879b7
  have hBridge3 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4035122327 : Int) * (4035122327 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16282212193853894929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P06AtanDown ^ 2) = (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanDown) := pow_two q11EdgeS000G023082P06AtanDown
  have hBridge10 : (q11EdgeS000G023082P06AtanDown ^ 2) = N3.frac (16282212193853894929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1144371547449621762196383501432794974486727819720165427454353970413393804982649838043162183245649 : Int) * (16282212193853894929 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P06AtanP5 * (q11EdgeS000G023082P06AtanDown ^ 2)) = N3.frac (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P06AtanP5 * (q11EdgeS000G023082P06AtanDown ^ 2)) = q11EdgeS000G023082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P06AtanDown ^ 2) 5 q11EdgeS000G023082P06AtanP5 q11EdgeS000G023082P06AtanP6 q11EdgeS000G023082P06AtanP5_exact hBridge19
def q11EdgeS000G023082P06AtanSeries : QI := ⟨((8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Rat) / (45045 * 2 ^ 481)), ((8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G023082P06AtanShifted : QI := ⟨((8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Rat) / (45045 * 2 ^ 481)), ((8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G023082P06AtanPositive : QI := ⟨((8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G023082P06AtanValue : QI := ⟨((1694837117879 : Rat) / 1099511627776), ((1694837117881 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4e73c3b30de47304 : q11EdgeS000G023082P06AtanSeries.lo = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad986ea87ff24aa1 : q11EdgeS000G023082P06AtanSeries.hi = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanSeries_exact : atser q11EdgeS000G023082P06AtanRatio = q11EdgeS000G023082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P06AtanRatio q11EdgeS000G023082P06AtanDown q11EdgeS000G023082P06AtanUp q11EdgeS000G023082P06AtanH0 q11EdgeS000G023082P06AtanP6 q11EdgeS000G023082P06AtanSeries
    q11EdgeS000G023082P06AtanDown_exact q11EdgeS000G023082P06AtanUp_exact q11EdgeS000G023082P06AtanH0_exact q11EdgeS000G023082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06AtanDown = N3.frac (4035122327) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G023082P06AtanUp = N3.frac (32280978617) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P06AtanH0 = N3.frac (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_06543366802af401
  have hBridge7 : q11EdgeS000G023082P06AtanP6 = N3.frac (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_840a590ec565655f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4035122327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4035122327 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4035122327 : Int) * (8330611812571376603461644147395494925941816268079717616435131916724816492234524425994924276924478441733342165464917 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (33615037722476701013753505787284440474883034326260285969932622944366611742793351631558978138492293853068377552198014921901859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanH0) = N3.frac (33615037722476701013753505787284440474883034326260285969932622944366611742793351631558978138492293853068377552198014921901859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4035122327 : Int) * (18632900364183682570931216813240623077669651485930884633936614625547312096306178350190550190006533933396285442413921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) = N3.frac (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) / (13 : Rat)) = N3.frac (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33615037722476701013753505787284440474883034326260285969932622944366611742793351631558978138492293853068377552198014921901859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanH0) - ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) / (13 : Rat))) = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33615037722476701013753505787284440474883034326260285969932622944366611742793351631558978138492293853068377552198014921901859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (75186032276284008671045314144385027404096265841188438965258855578340703634642234488897913776109457350530482327549485402714167 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8254611427973182873216580685675619295501697628223622818884524385858098496327643961037592727913096238514896904475762620541522934515386566801726953583 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanH0) + ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) / (13 : Rat))) = N3.frac (8254611427973182873216580685675619295501697628223622818884524385858098496327643961037592727913096238514896904475762620541522934515386566801726953583) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32280978617 : Int) * 137438953472 - (4035122327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G023082P06AtanUp - q11EdgeS000G023082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8254611427973182873216580685675619295501697628223622818884524385858098496327643961037592727913096238514896904475762620541522934515386566801726953583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanH0) + ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P06AtanUp - q11EdgeS000G023082P06AtanDown)) = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P06AtanSeries.lo = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e73c3b30de47304
  have hBridge52 : q11EdgeS000G023082P06AtanSeries.hi = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad986ea87ff24aa1
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanH0) - ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) / (13 : Rat))) = q11EdgeS000G023082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanH0) + ((q11EdgeS000G023082P06AtanDown * q11EdgeS000G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P06AtanUp - q11EdgeS000G023082P06AtanDown)) = q11EdgeS000G023082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c10c243eae0e1654 : q11EdgeS000G023082P06AtanShifted.lo = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60ab7f4b4bed93d0 : q11EdgeS000G023082P06AtanShifted.hi = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanShifted_exact : atanS q11EdgeS000G023082P06AtanReduced = q11EdgeS000G023082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P06AtanReduced q11EdgeS000G023082P06AtanRatio q11EdgeS000G023082P06AtanIndex q11EdgeS000G023082P06AtanSeries q11EdgeS000G023082P06AtanShifted
    q11EdgeS000G023082P06AtanIndex_exact q11EdgeS000G023082P06AtanRatio_exact q11EdgeS000G023082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06AtanSeries.lo = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e73c3b30de47304
  have hBridge5 : q11EdgeS000G023082P06AtanSeries.hi = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad986ea87ff24aa1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P06AtanSeries.lo) = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P06AtanSeries.hi) = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P06AtanShifted.lo = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c10c243eae0e1654
  have hBridge17 : q11EdgeS000G023082P06AtanShifted.hi = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_60ab7f4b4bed93d0
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P06AtanSeries.lo) = q11EdgeS000G023082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P06AtanSeries.hi) = q11EdgeS000G023082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f17dc1cdc88881ed : q11EdgeS000G023082P06AtanPositive.lo = N3.frac (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b36d69c283fb878 : q11EdgeS000G023082P06AtanPositive.hi = N3.frac (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P06AtanPositive_exact : atanP q11EdgeS000G023082P06AtanMagnitude = q11EdgeS000G023082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P06AtanMagnitude q11EdgeS000G023082P06AtanReduced q11EdgeS000G023082P06AtanShifted q11EdgeS000G023082P06AtanPositive
    q11EdgeS000G023082P06AtanReduced_exact q11EdgeS000G023082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06AtanMagnitude = N3.frac (585844270193192375827) (17200023975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt7 : (1 : Int) * 17200023975000000000 < (585844270193192375827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568644246218192375826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P06AtanShifted.lo = N3.frac (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c10c243eae0e1654
  have hBridge24 : q11EdgeS000G023082P06AtanShifted.hi = N3.frac (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_60ab7f4b4bed93d0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8254611428228967641465765157431824693363534848926433561792026276681377605875236904264686551789879643822720965496735650117728090648324583445171853423 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P06AtanShifted.hi) = N3.frac (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8254611427973182872695541482000971115411353601203034578974137263578662614298400091879691651725025553506834362007324081102346691985468632960917776273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P06AtanShifted.lo) = N3.frac (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P06AtanPositive.lo = N3.frac (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f17dc1cdc88881ed
  have hBridge46 : q11EdgeS000G023082P06AtanPositive.hi = N3.frac (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7b36d69c283fb878
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P06AtanShifted.hi) = q11EdgeS000G023082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P06AtanShifted.lo) = q11EdgeS000G023082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P06AtanValue_exact : atanI q11EdgeS000G023082P06AtanArgument = q11EdgeS000G023082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P06AtanArgument q11EdgeS000G023082P06AtanMagnitude q11EdgeS000G023082P06AtanPositive q11EdgeS000G023082P06AtanValue
    q11EdgeS000G023082P06AtanMagnitude_exact q11EdgeS000G023082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06AtanArgument = N3.frac (585844270193192375827) (17200023975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt7 : (0 : Int) * 17200023975000000000 ≤ (585844270193192375827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585844270193192375827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P06AtanPositive.lo = N3.frac (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f17dc1cdc88881ed
  have hBridge10 : q11EdgeS000G023082P06AtanPositive.hi = N3.frac (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7b36d69c283fb878
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694837117879 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5145816660001757777723433897659377474927472596282701532686770008593695576662079655522350520402868943181856916900614809450086180009841693645437497393967892858404864 rfl
  have hInt13 : (8268614185658285725837081670608108399918279144201563161173289896184631122727947524982407612483586893946857945790549944052085947238356026168393708179745285358325389 : Int) * 1099511627776 < ((1694837117879 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218378723031379355401262727708099035785936954816832520751444302865840784083783013786090199678269509000699392317363146494946094788495892247119302606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P06AtanPositive.lo) = N3.frac (1694837117879) 1099511627776 := root129_rdn_cert (1694837117879 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694837117881 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5145816700418717844906733806336455023190120043647911468114375885742595898762454604631711717406532975573635667292426300496299407633086436007530203411404597911093247 rfl
  have hInt17 : (8268614185663164433153984123266202658771772295291874798007288481818217076373297868016164700187601052460863196485098770792814810759674339075946591667346287252631923 : Int) * 1099511627776 ≤ (1694837117881 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218378682614419288217962819031021487523289507451622585323838425716940461983408064676729002674605476608920641925551655448732867165251149885026596588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G023082P06AtanPositive.hi) = N3.frac (1694837117881) 1099511627776 := root129_rup_cert (1694837117881 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P06AtanValue.lo = N3.frac (1694837117879) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082P06AtanValue.hi = N3.frac (1694837117881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694837117879 : Int) * 1099511627776 = (1694837117879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P06AtanPositive.lo) = q11EdgeS000G023082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694837117881 : Int) * 1099511627776 = (1694837117881 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P06AtanPositive.hi) = q11EdgeS000G023082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P06 : EV := ⟨⟨((-948700427915 : Rat) / 1099511627776), ((-948700427913 : Rat) / 1099511627776)⟩, ⟨((749588470009 : Rat) / 2199023255552), ((749588470011 : Rat) / 2199023255552)⟩, ⟨((1694837117879 : Rat) / 1099511627776), ((1694837117881 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082P06AtU_exact : edge q11EdgeS000G023082P06U q11EdgeS000G023082Y = q11EdgeS000G023082P06 := by
  refine q11Edge082_exact q11EdgeS000G023082P06U q11EdgeS000G023082Y q11EdgeS000G023082P06LogArgument q11EdgeS000G023082P06AtanArgument q11EdgeS000G023082P06LogValue q11EdgeS000G023082P06AtanValue q11EdgeS000G023082P06
    q11EdgeS000G023082P06LogArgument_exact q11EdgeS000G023082P06AtanArgument_exact q11EdgeS000G023082P06LogValue_exact q11EdgeS000G023082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P06U = N3.frac (1757532810579577127481) (1250406181029753845000) := rfl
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
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (1757532810579577127481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757532810579577127481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P06LogValue.lo = N3.frac (749588470009) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082P06LogValue.hi = N3.frac (749588470011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749588470009 : Int) * (2199023255552 : Int) = (749588470009 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) = N3.frac (749588470009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749588470011 : Int) * (2199023255552 : Int) = (749588470011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) = N3.frac (749588470011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P06AtanValue.lo = N3.frac (1694837117879) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082P06AtanValue.hi = N3.frac (1694837117881) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749588470009 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449434785543 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449434785543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757532810579577127481 : Int) * (-1449434785543 : Int) * (2749672270970392764009089597440000 : Int) = (-2547429192387195415306051206807183 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547429192387195415306051206807183) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1694837117879 : Int) * (4296362923391238693764202496 : Int) = (273292866199112823272109375 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.lo) = N3.frac (273292866199112823272109375) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547429192387195415306051206807183 : Int) * 4296362923391238693764202496 + (273292866199112823272109375 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-2372521758019763208411901206807183 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.lo)) = N3.frac (-2372521758019763208411901206807183) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749588470011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449434785541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449434785541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757532810579577127481 : Int) * (-1449434785541 : Int) * (2749672270970392764009089597440000 : Int) = (-2547429192383680349684892052552221 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547429192383680349684892052552221) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1694837117881 : Int) * (4296362923391238693764202496 : Int) = (273292866199435323721640625 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.hi) = N3.frac (273292866199435323721640625) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547429192383680349684892052552221 : Int) * 4296362923391238693764202496 + (273292866199435323721640625 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-2372521758016041742503042052552221 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.hi)) = N3.frac (-2372521758016041742503042052552221) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-948700427915 : Int) * 2749672270970392764009089597440000 ≤ (-2372521758019763208411901206807183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1334419851997080253438496438484992 rfl
  have hInt80 : (-2372521758019763208411901206807183 : Int) * 1099511627776 < ((-948700427915 : Int)+1) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415252418973312510570593158955007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.lo))) = N3.frac (-948700427915) 1099511627776 := root129_rdn_cert (-948700427915 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-948700427913 : Int)-1) * 2749672270970392764009089597440000 < (-2372521758016041742503042052552221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2676542620189307443421351986069503 rfl
  have hInt84 : (-2372521758016041742503042052552221 : Int) * 1099511627776 ≤ (-948700427913 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73129650781085320587737611370496 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.hi))) = N3.frac (-948700427913) 1099511627776 := root129_rup_cert (-948700427913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P06.g.lo = N3.frac (-948700427915) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-948700427915 : Int) * 1099511627776 = (-948700427915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.lo))) = q11EdgeS000G023082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P06.g.hi = N3.frac (-948700427913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-948700427913 : Int) * 1099511627776 = (-948700427913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P06AtanValue.hi))) = q11EdgeS000G023082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P06.l.lo = N3.frac (749588470009) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749588470009 : Int) * 2199023255552 = (749588470009 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.lo) = q11EdgeS000G023082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P06.l.hi = N3.frac (749588470011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749588470011 : Int) * 2199023255552 = (749588470011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P06LogValue.hi) = q11EdgeS000G023082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P06.a.lo = N3.frac (1694837117879) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694837117879 : Int) * 1099511627776 = (1694837117879 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082P06AtanValue.lo = q11EdgeS000G023082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P06.a.hi = N3.frac (1694837117881) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694837117881 : Int) * 1099511627776 = (1694837117881 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082P06AtanValue.hi = q11EdgeS000G023082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P06_exact : edge (q11EdgeS000G023082X - pinnedEdge 6) q11EdgeS000G023082Y = q11EdgeS000G023082P06 := by
  rw [q11EdgeS000G023082P06U_exact]
  exact q11EdgeS000G023082P06AtU_exact

end Li2Lean.P0.Q11Data
end
