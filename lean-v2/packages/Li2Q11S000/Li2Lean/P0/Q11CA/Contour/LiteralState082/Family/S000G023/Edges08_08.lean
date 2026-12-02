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
def q11EdgeS000G023082P08U : Rat := ((1444931265322138666231 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082P08LogArgument : Rat := ((2090488928928101859314541544711087619745361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082P08AtanArgument : Rat := ((1444931265322138666231 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082P08U_exact : q11EdgeS000G023082X - pinnedEdge 8 = q11EdgeS000G023082P08U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (40 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (1444931265322138666231 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 8) = N3.frac (1444931265322138666231) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P08U = N3.frac (1444931265322138666231) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1444931265322138666231 : Int) * 1250406181029753845000 = (1444931265322138666231 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 8) = q11EdgeS000G023082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P08LogArgument_exact : q11EdgeS000G023082P08U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P08LogArgument := by
  have hBridge1 : q11EdgeS000G023082P08U = N3.frac (1444931265322138666231) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1444931265322138666231 : Int) * (1444931265322138666231 : Int) * (1563515617557413544393917181292284025000000 : Int) = (2087826361505436686108916544711087619745361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082P08U * q11EdgeS000G023082P08U) = N3.frac (2087826361505436686108916544711087619745361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08U ^ 2) = (q11EdgeS000G023082P08U * q11EdgeS000G023082P08U) := pow_two q11EdgeS000G023082P08U
  have hBridge8 : (q11EdgeS000G023082P08U ^ 2) = N3.frac (2087826361505436686108916544711087619745361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2087826361505436686108916544711087619745361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (2090488928928101859314541544711087619745361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P08U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P08LogArgument = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2090488928928101859314541544711087619745361 : Int) * 1563515617557413544393917181292284025000000 = (2090488928928101859314541544711087619745361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P08U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P08AtanArgument_exact : q11EdgeS000G023082P08U / q11EdgeS000G023082Y = q11EdgeS000G023082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P08U = N3.frac (1444931265322138666231) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1444931265322138666231 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (1444931265322138666231 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P08U / q11EdgeS000G023082Y) = N3.frac (1444931265322138666231) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P08AtanArgument = N3.frac (1444931265322138666231) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1444931265322138666231 : Int) * 51600071925000000000 = (1444931265322138666231 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P08U / q11EdgeS000G023082Y) = q11EdgeS000G023082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P08LogK : Int := 1
def q11EdgeS000G023082P08LogDown : Rat := ((367523812887 : Rat) / 549755813888)
def q11EdgeS000G023082P08LogUp : Rat := ((735047625775 : Rat) / 1099511627776)
def q11EdgeS000G023082P08LogY : Rat := ((-182232001001 : Rat) / 917279626775)
theorem q11EdgeS000G023082P08LogK_exact : logRed q11EdgeS000G023082P08LogArgument = q11EdgeS000G023082P08LogK := by
  have hBridge1 : q11EdgeS000G023082P08LogArgument = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-282715285755668141181298958516851596311759 : Int) * 2090488928928101859314541544711087619745361 + (378002731967764606045241890435754632762974 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P08LogArgument.num = (2090488928928101859314541544711087619745361 : Int) ∧ q11EdgeS000G023082P08LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-282715285755668141181298958516851596311759) (378002731967764606045241890435754632762974) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2090488928928101859314541544711087619745361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2090488928928101859314541544711087619745361 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2090488928928101859314541544711087619745361 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2090488928928101859314541544711087619745361 : Int) * 1 * (1563515617557413544393917181292284025000000 : Int) = (2090488928928101859314541544711087619745361 : Int) * 1563515617557413544393917181292284025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P08LogArgument / pow2z (0 : Int)) = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt41 : (4 : Int) * 1563515617557413544393917181292284025000000 < (2090488928928101859314541544711087619745361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17404316554651400367955908964126759236082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2090488928928101859314541544711087619745361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G023082P08LogDown_exact : rdn (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK) = q11EdgeS000G023082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogArgument = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127031235114827088787834362584568050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2090488928928101859314541544711087619745361 : Int) * 1 * (3127031235114827088787834362584568050000000 : Int) = (2090488928928101859314541544711087619745361 : Int) * 1563515617557413544393917181292284025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK) = N3.frac (2090488928928101859314541544711087619745361) (3127031235114827088787834362584568050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127031235114827088787834362584568050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735047625774 : Int) * 3127031235114827088787834362584568050000000 ≤ (2090488928928101859314541544711087619745361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1151620326825777579506028977746271034747136 rfl
  have hInt18 : (2090488928928101859314541544711087619745361 : Int) * 1099511627776 < ((735047625774 : Int)+1) * 3127031235114827088787834362584568050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975410908289049509281805384838297015252863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK)) = N3.frac (735047625774) 1099511627776 := root129_rdn_cert (735047625774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P08LogDown = N3.frac (367523812887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735047625774 : Int) * 549755813888 = (367523812887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK)) = q11EdgeS000G023082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P08LogUp_exact : rup (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK) = q11EdgeS000G023082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogArgument = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127031235114827088787834362584568050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2090488928928101859314541544711087619745361 : Int) * 1 * (3127031235114827088787834362584568050000000 : Int) = (2090488928928101859314541544711087619745361 : Int) * 1563515617557413544393917181292284025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK) = N3.frac (2090488928928101859314541544711087619745361) (3127031235114827088787834362584568050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127031235114827088787834362584568050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735047625775 : Int)-1) * 3127031235114827088787834362584568050000000 < (2090488928928101859314541544711087619745361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151620326825777579506028977746271034747135 rfl
  have hInt18 : (2090488928928101859314541544711087619745361 : Int) * 1099511627776 ≤ (735047625775 : Int) * 3127031235114827088787834362584568050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1975410908289049509281805384838297015252864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK)) = N3.frac (735047625775) 1099511627776 := root129_rup_cert (735047625775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P08LogUp = N3.frac (735047625775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735047625775 : Int) * 1099511627776 = (735047625775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P08LogArgument / pow2z q11EdgeS000G023082P08LogK)) = q11EdgeS000G023082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P08LogY_exact : logCoordinate q11EdgeS000G023082P08LogDown = q11EdgeS000G023082P08LogY := by
  have hBridge1 : q11EdgeS000G023082P08LogDown = N3.frac (367523812887) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367523812887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182232001001 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P08LogDown - (1 : Rat)) = N3.frac (-182232001001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367523812887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917279626775 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P08LogDown + (1 : Rat)) = N3.frac (917279626775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182232001001 : Int) * 549755813888 * (917279626775 : Int) = (-182232001001 : Int) * 549755813888 * (917279626775 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P08LogDown - (1 : Rat)) / (q11EdgeS000G023082P08LogDown + (1 : Rat))) = N3.frac (-182232001001) (917279626775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P08LogDown = ((q11EdgeS000G023082P08LogDown - (1 : Rat)) / (q11EdgeS000G023082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P08LogDown = N3.frac (-182232001001) (917279626775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt23 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182232001001 : Int) * 917279626775 = (-182232001001 : Int) * 917279626775 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P08LogDown = q11EdgeS000G023082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P08LogH0 : Rat := ((296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188 : Rat) / 292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125)
def q11EdgeS000G023082P08LogH1 : Rat := ((118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063 : Rat) / 347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125)
def q11EdgeS000G023082P08LogH2 : Rat := ((84962031780479070948427978256779426938227457692402257668345629526803038688 : Rat) / 412803832781516703216361119336200332087165296179549745417851437317626953125)
def q11EdgeS000G023082P08LogH3 : Rat := ((72308748239284637678492506328700056291262938522063 : Rat) / 490614325997868298094406389534400208535669895703125)
def q11EdgeS000G023082P08LogH4 : Rat := ((9554297570360772450924884 : Rat) / 83298789455951846393161875)
def q11EdgeS000G023082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P08LogP1 : Rat := ((33208502188828465002001 : Rat) / 841401913696483296900625)
def q11EdgeS000G023082P08LogP2 : Rat := ((1102804617625424951007949620015916516934004001 : Rat) / 707957180372104326254554674652814153731125390625)
def q11EdgeS000G023082P08LogP3 : Rat := ((36622489558264062879725047483597608556341604385662832763073407006001 : Rat) / 595676526380254982996192091394228473430252952640042922680882304931640625)
def q11EdgeS000G023082P08LogP4 : Rat := ((1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001 : Rat) / 501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625)
def q11EdgeS000G023082P08LogP5 : Rat := ((40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001 : Rat) / 421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625)
def q11EdgeS000G023082P08LogP6 : Rat := ((1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001 : Rat) / 354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625)
theorem q11EdgeS000G023082P08LogH6_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 6 0 = q11EdgeS000G023082P08LogH6 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P08LogH5_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 5 1 = q11EdgeS000G023082P08LogH5 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33208502188828465002001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841401913696483296900625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH6)) = q11EdgeS000G023082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 5 0 q11EdgeS000G023082P08LogH6 q11EdgeS000G023082P08LogH5 q11EdgeS000G023082P08LogH6_exact hBridge32
theorem q11EdgeS000G023082P08LogH4_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 4 2 = q11EdgeS000G023082P08LogH4 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH4 = N3.frac (9554297570360772450924884) (83298789455951846393161875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9255421050661316265906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33208502188828465002001 : Int) * (1 : Int) * (9255421050661316265906875 : Int) = (33208502188828465002001 : Int) * 841401913696483296900625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH5) = N3.frac (33208502188828465002001) (9255421050661316265906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9255421050661316265906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83298789455951846393161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9255421050661316265906875 + (33208502188828465002001 : Int) * 9) * (83298789455951846393161875 : Int) = (9554297570360772450924884 : Int) * 9 * 9255421050661316265906875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH5)) = N3.frac (9554297570360772450924884) (83298789455951846393161875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83298789455951846393161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83298789455951846393161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9554297570360772450924884 : Int) * 83298789455951846393161875 = (9554297570360772450924884 : Int) * 83298789455951846393161875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH5)) = q11EdgeS000G023082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 4 1 q11EdgeS000G023082P08LogH5 q11EdgeS000G023082P08LogH4 q11EdgeS000G023082P08LogH5_exact hBridge32
theorem q11EdgeS000G023082P08LogH3_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 3 3 = q11EdgeS000G023082P08LogH3 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH3 = N3.frac (72308748239284637678492506328700056291262938522063) (490614325997868298094406389534400208535669895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P08LogH4 = N3.frac (9554297570360772450924884) (83298789455951846393161875) := rfl
  have hInt19 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83298789455951846393161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70087760856838328299200912790628601219381413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33208502188828465002001 : Int) * (9554297570360772450924884 : Int) * (70087760856838328299200912790628601219381413671875 : Int) = (317283911778044197041656219724493581697360692884 : Int) * 841401913696483296900625 * 83298789455951846393161875 := rfl
  have hBridge23 : ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH4) = N3.frac (317283911778044197041656219724493581697360692884) (70087760856838328299200912790628601219381413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70087760856838328299200912790628601219381413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490614325997868298094406389534400208535669895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70087760856838328299200912790628601219381413671875 + (317283911778044197041656219724493581697360692884 : Int) * 7) * (490614325997868298094406389534400208535669895703125 : Int) = (72308748239284637678492506328700056291262938522063 : Int) * 7 * 70087760856838328299200912790628601219381413671875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH4)) = N3.frac (72308748239284637678492506328700056291262938522063) (490614325997868298094406389534400208535669895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490614325997868298094406389534400208535669895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490614325997868298094406389534400208535669895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72308748239284637678492506328700056291262938522063 : Int) * 490614325997868298094406389534400208535669895703125 = (72308748239284637678492506328700056291262938522063 : Int) * 490614325997868298094406389534400208535669895703125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH4)) = q11EdgeS000G023082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 3 2 q11EdgeS000G023082P08LogH4 q11EdgeS000G023082P08LogH3 q11EdgeS000G023082P08LogH4_exact hBridge32
theorem q11EdgeS000G023082P08LogH2_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 2 4 = q11EdgeS000G023082P08LogH2 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH2 = N3.frac (84962031780479070948427978256779426938227457692402257668345629526803038688) (412803832781516703216361119336200332087165296179549745417851437317626953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P08LogH3 = N3.frac (72308748239284637678492506328700056291262938522063) (490614325997868298094406389534400208535669895703125) := rfl
  have hInt19 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490614325997868298094406389534400208535669895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33208502188828465002001 : Int) * (72308748239284637678492506328700056291262938522063 : Int) * (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) = (2401265224175730305155754389539360520794398456492308584775342063277648063 : Int) * 841401913696483296900625 * 490614325997868298094406389534400208535669895703125 := rfl
  have hBridge23 : ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH3) = N3.frac (2401265224175730305155754389539360520794398456492308584775342063277648063) (412803832781516703216361119336200332087165296179549745417851437317626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 412803832781516703216361119336200332087165296179549745417851437317626953125 + (2401265224175730305155754389539360520794398456492308584775342063277648063 : Int) * 5) * (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) = (84962031780479070948427978256779426938227457692402257668345629526803038688 : Int) * 5 * 412803832781516703216361119336200332087165296179549745417851437317626953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH3)) = N3.frac (84962031780479070948427978256779426938227457692402257668345629526803038688) (412803832781516703216361119336200332087165296179549745417851437317626953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84962031780479070948427978256779426938227457692402257668345629526803038688 : Int) * 412803832781516703216361119336200332087165296179549745417851437317626953125 = (84962031780479070948427978256779426938227457692402257668345629526803038688 : Int) * 412803832781516703216361119336200332087165296179549745417851437317626953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH3)) = q11EdgeS000G023082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 2 3 q11EdgeS000G023082P08LogH3 q11EdgeS000G023082P08LogH2 q11EdgeS000G023082P08LogH3_exact hBridge32
theorem q11EdgeS000G023082P08LogH1_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 1 5 = q11EdgeS000G023082P08LogH1 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH1 = N3.frac (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063) (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P08LogH2 = N3.frac (84962031780479070948427978256779426938227457692402257668345629526803038688) (412803832781516703216361119336200332087165296179549745417851437317626953125) := rfl
  have hInt19 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412803832781516703216361119336200332087165296179549745417851437317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33208502188828465002001 : Int) * (84962031780479070948427978256779426938227457692402257668345629526803038688 : Int) * (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) = (2821461818349352833108101370206704031285819822050012048795924795722778994475779133473786800414688 : Int) * 841401913696483296900625 * 412803832781516703216361119336200332087165296179549745417851437317626953125 := rfl
  have hBridge23 : ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH2) = N3.frac (2821461818349352833108101370206704031285819822050012048795924795722778994475779133473786800414688) (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 + (2821461818349352833108101370206704031285819822050012048795924795722778994475779133473786800414688 : Int) * 3) * (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) = (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063 : Int) * 3 * 347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH2)) = N3.frac (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063) (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063 : Int) * 347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 = (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063 : Int) * 347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH2)) = q11EdgeS000G023082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 1 4 q11EdgeS000G023082P08LogH2 q11EdgeS000G023082P08LogH1 q11EdgeS000G023082P08LogH2_exact hBridge32
theorem q11EdgeS000G023082P08LogH0_exact : hsum (q11EdgeS000G023082P08LogY ^ 2) 0 6 = q11EdgeS000G023082P08LogH0 := by
  have hBridge1 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt2 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge6 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge8 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P08LogH0 = N3.frac (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188) (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P08LogH1 = N3.frac (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063) (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125) := rfl
  have hInt19 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33208502188828465002001 : Int) * (118599440112886432685302952017652945339664998309787884095194405817437433243811445156848878353149063 : Int) * (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) = (3938509766582619552215837735641602111883505553905756357240541906888541719920243623123684532808632003089346088062946275063 : Int) * 841401913696483296900625 * 347333934883611239556584551942338723925137535463213616139195443065143962748006998070125274658203125 := rfl
  have hBridge23 : ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH1) = N3.frac (3938509766582619552215837735641602111883505553905756357240541906888541719920243623123684532808632003089346088062946275063) (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 + (3938509766582619552215837735641602111883505553905756357240541906888541719920243623123684532808632003089346088062946275063 : Int) * 1) * (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) = (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188 : Int) * 1 * 292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH1)) = N3.frac (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188) (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188 : Int) * 292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 = (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188 : Int) * 292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P08LogY ^ 2) * q11EdgeS000G023082P08LogH1)) = q11EdgeS000G023082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 0 5 q11EdgeS000G023082P08LogH1 q11EdgeS000G023082P08LogH0 q11EdgeS000G023082P08LogH1_exact hBridge32
theorem q11EdgeS000G023082P08LogP0_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P08LogP0 := by
  have hBridge1 : q11EdgeS000G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P08LogP1_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P08LogP1 := by
  have hBridge1 : q11EdgeS000G023082P08LogP1 = N3.frac (33208502188828465002001) (841401913696483296900625) := rfl
  have hBridge2 : q11EdgeS000G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt4 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge8 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge10 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33208502188828465002001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 1 * 841401913696483296900625 := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogP0 * (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33208502188828465002001 : Int) * 841401913696483296900625 = (33208502188828465002001 : Int) * 841401913696483296900625 := rfl
  have hBridge19 : (q11EdgeS000G023082P08LogP0 * (q11EdgeS000G023082P08LogY ^ 2)) = q11EdgeS000G023082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 0 q11EdgeS000G023082P08LogP0 q11EdgeS000G023082P08LogP1 q11EdgeS000G023082P08LogP0_exact hBridge19
theorem q11EdgeS000G023082P08LogP2_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P08LogP2 := by
  have hBridge1 : q11EdgeS000G023082P08LogP2 = N3.frac (1102804617625424951007949620015916516934004001) (707957180372104326254554674652814153731125390625) := rfl
  have hBridge2 : q11EdgeS000G023082P08LogP1 = N3.frac (33208502188828465002001) (841401913696483296900625) := rfl
  have hBridge3 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt4 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge8 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge10 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge9.trans hBridge8
  have hInt11 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707957180372104326254554674652814153731125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33208502188828465002001 : Int) * (33208502188828465002001 : Int) * (707957180372104326254554674652814153731125390625 : Int) = (1102804617625424951007949620015916516934004001 : Int) * 841401913696483296900625 * 841401913696483296900625 := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogP1 * (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (1102804617625424951007949620015916516934004001) (707957180372104326254554674652814153731125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707957180372104326254554674652814153731125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707957180372104326254554674652814153731125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1102804617625424951007949620015916516934004001 : Int) * 707957180372104326254554674652814153731125390625 = (1102804617625424951007949620015916516934004001 : Int) * 707957180372104326254554674652814153731125390625 := rfl
  have hBridge19 : (q11EdgeS000G023082P08LogP1 * (q11EdgeS000G023082P08LogY ^ 2)) = q11EdgeS000G023082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 1 q11EdgeS000G023082P08LogP1 q11EdgeS000G023082P08LogP2 q11EdgeS000G023082P08LogP1_exact hBridge19
theorem q11EdgeS000G023082P08LogP3_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P08LogP3 := by
  have hBridge1 : q11EdgeS000G023082P08LogP3 = N3.frac (36622489558264062879725047483597608556341604385662832763073407006001) (595676526380254982996192091394228473430252952640042922680882304931640625) := rfl
  have hBridge2 : q11EdgeS000G023082P08LogP2 = N3.frac (1102804617625424951007949620015916516934004001) (707957180372104326254554674652814153731125390625) := rfl
  have hBridge3 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt4 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge8 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge10 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge9.trans hBridge8
  have hInt11 : (707957180372104326254554674652814153731125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595676526380254982996192091394228473430252952640042922680882304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1102804617625424951007949620015916516934004001 : Int) * (33208502188828465002001 : Int) * (595676526380254982996192091394228473430252952640042922680882304931640625 : Int) = (36622489558264062879725047483597608556341604385662832763073407006001 : Int) * 707957180372104326254554674652814153731125390625 * 841401913696483296900625 := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogP2 * (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (36622489558264062879725047483597608556341604385662832763073407006001) (595676526380254982996192091394228473430252952640042922680882304931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595676526380254982996192091394228473430252952640042922680882304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595676526380254982996192091394228473430252952640042922680882304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36622489558264062879725047483597608556341604385662832763073407006001 : Int) * 595676526380254982996192091394228473430252952640042922680882304931640625 = (36622489558264062879725047483597608556341604385662832763073407006001 : Int) * 595676526380254982996192091394228473430252952640042922680882304931640625 := rfl
  have hBridge19 : (q11EdgeS000G023082P08LogP2 * (q11EdgeS000G023082P08LogY ^ 2)) = q11EdgeS000G023082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 2 q11EdgeS000G023082P08LogP2 q11EdgeS000G023082P08LogP3 q11EdgeS000G023082P08LogP2_exact hBridge19
theorem q11EdgeS000G023082P08LogP4_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P08LogP4 := by
  have hBridge1 : q11EdgeS000G023082P08LogP4 = N3.frac (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001) (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625) := rfl
  have hBridge2 : q11EdgeS000G023082P08LogP3 = N3.frac (36622489558264062879725047483597608556341604385662832763073407006001) (595676526380254982996192091394228473430252952640042922680882304931640625) := rfl
  have hBridge3 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt4 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge8 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge10 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge9.trans hBridge8
  have hInt11 : (595676526380254982996192091394228473430252952640042922680882304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36622489558264062879725047483597608556341604385662832763073407006001 : Int) * (33208502188828465002001 : Int) * (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 : Int) = (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001 : Int) * 595676526380254982996192091394228473430252952640042922680882304931640625 * 841401913696483296900625 := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogP3 * (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001) (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001 : Int) * 501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 = (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001 : Int) * 501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 := rfl
  have hBridge19 : (q11EdgeS000G023082P08LogP3 * (q11EdgeS000G023082P08LogY ^ 2)) = q11EdgeS000G023082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 3 q11EdgeS000G023082P08LogP3 q11EdgeS000G023082P08LogP4 q11EdgeS000G023082P08LogP3_exact hBridge19
theorem q11EdgeS000G023082P08LogP5_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P08LogP5 := by
  have hBridge1 : q11EdgeS000G023082P08LogP5 = N3.frac (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001) (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625) := rfl
  have hBridge2 : q11EdgeS000G023082P08LogP4 = N3.frac (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001) (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625) := rfl
  have hBridge3 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt4 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge8 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge10 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge9.trans hBridge8
  have hInt11 : (501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1216178024655959736508287658657192879140666203304022939641409031284169676124324505884008001 : Int) * (33208502188828465002001 : Int) * (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 : Int) = (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001 : Int) * 501203369240420259100410608863403642027615491288908536997396021739024477269851368066558837890625 * 841401913696483296900625 := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogP4 * (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001) (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001 : Int) * 421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 = (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001 : Int) * 421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 := rfl
  have hBridge19 : (q11EdgeS000G023082P08LogP4 * (q11EdgeS000G023082P08LogY ^ 2)) = q11EdgeS000G023082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 4 q11EdgeS000G023082P08LogP4 q11EdgeS000G023082P08LogP5 q11EdgeS000G023082P08LogP4_exact hBridge19
theorem q11EdgeS000G023082P08LogP6_exact : (q11EdgeS000G023082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P08LogP6 := by
  have hBridge1 : q11EdgeS000G023082P08LogP6 = N3.frac (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001) (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625) := rfl
  have hBridge2 : q11EdgeS000G023082P08LogP5 = N3.frac (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001) (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625) := rfl
  have hBridge3 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hInt4 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge8 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge10 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge9.trans hBridge8
  have hInt11 : (421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40387450593792517786705546103093700836763348075789613597564664188304678974663180816001060599109974212822365010001 : Int) * (33208502188828465002001 : Int) * (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 : Int) = (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001 : Int) * 421713474030014737957310348288744051760060360184323144206319796642362357700041170149161799630494694922561740875244140625 * 841401913696483296900625 := rfl
  have hBridge15 : (q11EdgeS000G023082P08LogP5 * (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001) (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001 : Int) * 354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 = (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001 : Int) * 354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 := rfl
  have hBridge19 : (q11EdgeS000G023082P08LogP5 * (q11EdgeS000G023082P08LogY ^ 2)) = q11EdgeS000G023082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08LogY ^ 2) 5 q11EdgeS000G023082P08LogP5 q11EdgeS000G023082P08LogP6 q11EdgeS000G023082P08LogP5_exact hBridge19
def q11EdgeS000G023082P08LogPositive : QI := ⟨((319365343397 : Rat) / 1099511627776), ((319365346837 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P08LogPositive_exact : logPos q11EdgeS000G023082P08LogArgument q11EdgeS000G023082P08LogK = q11EdgeS000G023082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P08LogArgument q11EdgeS000G023082P08LogK q11EdgeS000G023082P08LogDown q11EdgeS000G023082P08LogUp q11EdgeS000G023082P08LogY q11EdgeS000G023082P08LogH0 q11EdgeS000G023082P08LogP6 q11EdgeS000G023082P08LogPositive
    q11EdgeS000G023082P08LogDown_exact q11EdgeS000G023082P08LogUp_exact q11EdgeS000G023082P08LogY_exact q11EdgeS000G023082P08LogH0_exact q11EdgeS000G023082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08LogDown = N3.frac (367523812887) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082P08LogUp = N3.frac (735047625775) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P08LogY = N3.frac (-182232001001) (917279626775) := rfl
  have hBridge7 : q11EdgeS000G023082P08LogH0 = N3.frac (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188) (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125) := rfl
  have hBridge8 : q11EdgeS000G023082P08LogP6 = N3.frac (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001) (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367523812887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367523812886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917279626775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917279626774 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182232001001 : Int) * 1 < (0 : Int) * 917279626775 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182232001000 rfl
  have hBridge16 : q11EdgeS000G023082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082P08LogY) = N3.frac (182232001001) (917279626775) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182232001001) (917279626775))
  have hInt18 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182232001001 : Int) * (296185947269382832956631909099741229981605335161641695292220160980045655606048774536492811676741455584424632514607135728188 : Int) * (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) = (-53974557839276305632005161848652584830848874648763229913295201363228061053427181542988981368505253422479066672410944705140898479916188 : Int) * 917279626775 * 292247437502800213404416071364099627869721829607735938934979619073157113886128530913369127143932823581335286426544189453125 := rfl
  have hBridge22 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0) = N3.frac (-53974557839276305632005161848652584830848874648763229913295201363228061053427181542988981368505253422479066672410944705140898479916188) (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-53974557839276305632005161848652584830848874648763229913295201363228061053427181542988981368505253422479066672410944705140898479916188 : Int) * (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) = (-107949115678552611264010323697305169661697749297526459826590402726456122106854363085977962737010506844958133344821889410281796959832376 : Int) * 1 * 268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) = N3.frac (-107949115678552611264010323697305169661697749297526459826590402726456122106854363085977962737010506844958133344821889410281796959832376) (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325478810696889717115567044994895134822744396483023687650748305815310385449559852744147210132754341275052315932486334387261508939255976842343807220458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182232001001 : Int) * (1341206741445160315474841651962663876150170396029084615520373203897562602066230565598752841038893512981194853134997789410056030850012001 : Int) * (325478810696889717115567044994895134822744396483023687650748305815310385449559852744147210132754341275052315932486334387261508939255976842343807220458984375 : Int) = (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * 917279626775 * 354830524080446610675315404554211363562140853352350078581901256481561612354343955710546485480405530153722208655435264926836147367954254150390625 := rfl
  have hBridge32 : ((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) = N3.frac (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001) (325478810696889717115567044994895134822744396483023687650748305815310385449559852744147210132754341275052315932486334387261508939255976842343807220458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917279626775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182232001001 : Int) * (-182232001001 : Int) * (841401913696483296900625 : Int) = (33208502188828465002001 : Int) * 917279626775 * 917279626775 := rfl
  have hBridge37 : (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) = N3.frac (33208502188828465002001) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082P08LogY ^ 2) = (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogY) := pow_two q11EdgeS000G023082P08LogY
  have hBridge39 : (q11EdgeS000G023082P08LogY ^ 2) = N3.frac (33208502188828465002001) (841401913696483296900625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841401913696483296900625 - (33208502188828465002001 : Int) * 1) * (841401913696483296900625 : Int) = (808193411507654831898624 : Int) * 1 * 841401913696483296900625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2)) = N3.frac (808193411507654831898624) (841401913696483296900625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325478810696889717115567044994895134822744396483023687650748305815310385449559852744147210132754341275052315932486334387261508939255976842343807220458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841401913696483296900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312632793090440667974173921143753300902377557815162671938515369779840466607461605445573871109364542703879845854311235839655896033525760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808193411507654831898624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * 841401913696483296900625 * (312632793090440667974173921143753300902377557815162671938515369779840466607461605445573871109364542703879845854311235839655896033525760000000000000000000000 : Int) = (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * 325478810696889717115567044994895134822744396483023687650748305815310385449559852744147210132754341275052315932486334387261508939255976842343807220458984375 * (808193411507654831898624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))) = N3.frac (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001) (312632793090440667974173921143753300902377557815162671938515369779840466607461605445573871109364542703879845854311235839655896033525760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312632793090440667974173921143753300902377557815162671938515369779840466607461605445573871109364542703879845854311235839655896033525760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * (156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 : Int) = (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * 1 * 312632793090440667974173921143753300902377557815162671938515369779840466607461605445573871109364542703879845854311235839655896033525760000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2)))) = N3.frac (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001) (156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G023082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G023082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G023082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735047625775 : Int) * 549755813888 - (367523812887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G023082P08LogUp - q11EdgeS000G023082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735047625774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367523812887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735047625774 : Int) = (1 : Int) * 1099511627776 * (367523812887 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082P08LogUp - q11EdgeS000G023082P08LogDown) / q11EdgeS000G023082P08LogDown) = N3.frac (1) (735047625774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8526348902466563672022925122102362751883024304049891052868600993995649089294407421242923757528123891923995796026670068354251710005248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-107949115678552611264010323697305169661697749297526459826590402726456122106854363085977962737010506844958133344821889410281796959832376 : Int) * 156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 - (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * 268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875) * (8526348902466563672022925122102362751883024304049891052868600993995649089294407421242923757528123891923995796026670068354251710005248000000000000000000000 : Int) = (-3433442125471753527262474523693790936610721407682110551420271929993597314729565468251578879021466552605147692457069844140017011558786229216400271149672061 : Int) * 268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 * 156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) = N3.frac (-3433442125471753527262474523693790936610721407682110551420271929993597314729565468251578879021466552605147692457069844140017011558786229216400271149672061) (8526348902466563672022925122102362751883024304049891052868600993995649089294407421242923757528123891923995796026670068354251710005248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8526348902466563672022925122102362751883024304049891052868600993995649089294407421242923757528123891923995796026670068354251710005248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1705269780493312734404585024420472550376604860809978210573720198799129817858881484248584751505624778384799159205334013670850342001049600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3433442125471753527262474523693790936610721407682110551420271929993597314729565468251578879021466552605147692457069844140017011558786229216400271149672061 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8526348902466563672022925122102362751883024304049891052868600993995649089294407421242923757528123891923995796026670068354251710005248000000000000000000000) * (1705269780493312734404585024420472550376604860809978210573720198799129817858881484248584751505624778384799159205334013670850342001049600000000000000000000 : Int) = (495314515348665840135919853974045198001413319038289930900755418268666494562245742802147408831937259180684076726712762396660158570064644182125934980829671 : Int) * 8526348902466563672022925122102362751883024304049891052868600993995649089294407421242923757528123891923995796026670068354251710005248000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogK : Rat) * L2.lo)) = N3.frac (495314515348665840135919853974045198001413319038289930900755418268666494562245742802147408831937259180684076726712762396660158570064644182125934980829671) (1705269780493312734404585024420472550376604860809978210573720198799129817858881484248584751505624778384799159205334013670850342001049600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66992741376523000280180125959375707336223762388963429701110436381394385701598915452622972380578116293688538397352407679926263435755520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-107949115678552611264010323697305169661697749297526459826590402726456122106854363085977962737010506844958133344821889410281796959832376 : Int) * 156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 + (244410788249582402796216819710776657093224391635492714080622349828554205201193493098488723892551236537521506970672965147906117813325473847094013001 : Int) * 268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875) * (66992741376523000280180125959375707336223762388963429701110436381394385701598915452622972380578116293688538397352407679926263435755520000000000000000000000 : Int) = (-26977045062068816357420240289408226178418533551881390073594095952273393334114409935239411393606902433996529122858542800523306392613790818135595975809697907 : Int) * 268072620398518717768993126077673071786254828185654166719032295975657228846404148685894282804394222120359150389478177554607391357421875 * 156316396545220333987086960571876650451188778907581335969257684889920233303730802722786935554682271351939922927155617919827948016762880000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) = N3.frac (-26977045062068816357420240289408226178418533551881390073594095952273393334114409935239411393606902433996529122858542800523306392613790818135595975809697907) (66992741376523000280180125959375707336223762388963429701110436381394385701598915452622972380578116293688538397352407679926263435755520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66992741376523000280180125959375707336223762388963429701110436381394385701598915452622972380578116293688538397352407679926263435755520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735047625774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26977045062068816357420240289408226178418533551881390073594095952273393334114409935239411393606902433996529122858542800523306392613790818135595975809697907 : Int) * 735047625774 + (1 : Int) * 66992741376523000280180125959375707336223762388963429701110436381394385701598915452622972380578116293688538397352407679926263435755520000000000000000000000) * (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 : Int) = (-188839315433843729733074684066564531371885974877520234527970040026128818089909723456285552551339253933610960186050567145579873026681175726949171830667885349 : Int) * 66992741376523000280180125959375707336223762388963429701110436381394385701598915452622972380578116293688538397352407679926263435755520000000000000000000000 * 735047625774 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogUp - q11EdgeS000G023082P08LogDown) / q11EdgeS000G023082P08LogDown)) = N3.frac (-188839315433843729733074684066564531371885974877520234527970040026128818089909723456285552551339253933610960186050567145579873026681175726949171830667885349) (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-188839315433843729733074684066564531371885974877520234527970040026128818089909723456285552551339253933610960186050567145579873026681175726949171830667885349 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000) * (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 : Int) = (136211493187985820304208323769092060594053626162241206749206222484125064232741729622811583923535345142528644805598330755258425984601310883796959046342526171 : Int) * 468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogUp - q11EdgeS000G023082P08LogDown) / q11EdgeS000G023082P08LogDown)) + ((q11EdgeS000G023082P08LogK : Rat) * L2.hi)) = N3.frac (136211493187985820304208323769092060594053626162241206749206222484125064232741729622811583923535345142528644805598330755258425984601310883796959046342526171) (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1705269780493312734404585024420472550376604860809978210573720198799129817858881484248584751505624778384799159205334013670850342001049600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319365343397 : Int) * 1705269780493312734404585024420472550376604860809978210573720198799129817858881484248584751505624778384799159205334013670850342001049600000000000000000000 ≤ (495314515348665840135919853974045198001413319038289930900755418268666494562245742802147408831937259180684076726712762396660158570064644182125934980829671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318480592498479074750811141893387316798894012156424175354023827722920719141017317252124531364542814503256374269921933097955831806043774997970916208541696 rfl
  have hInt115 : (495314515348665840135919853974045198001413319038289930900755418268666494562245742802147408831937259180684076726712762396660158570064644182125934980829671 : Int) * 1099511627776 < ((319365343397 : Int)+1) * 1705269780493312734404585024420472550376604860809978210573720198799129817858881484248584751505624778384799159205334013670850342001049600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1386789187994833659653773882527085233577710848653554035219696371076209098717864166996460220141081963881542784935412080572894510195005825002029083791458303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogK : Rat) * L2.lo))) = N3.frac (319365343397) 1099511627776 := root129_rdn_cert (319365343397 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319365346837 : Int)-1) * 468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 < (136211493187985820304208323769092060594053626162241206749206222484125064232741729622811583923535345142528644805598330755258425984601310883796959046342526171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467812484009367845371512965104407254888105446055622774445044325442337819960614639663129152053964653712260886607387046409636300716276584522879569528090525695 rfl
  have hInt119 : (136211493187985820304208323769092060594053626162241206749206222484125064232741729622811583923535345142528644805598330755258425984601310883796959046342526171 : Int) * 1099511627776 ≤ (319365346837 : Int) * 468949189635661001961260881715629951353566336722744007907773054669760699911192408168360806664046814055819768781466853759483844050288640000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136705626293156589747916611222696465460890667121233462728729227422879950577768505231654610082160343558882174079807349847543334012055477120430471909474304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogUp - q11EdgeS000G023082P08LogDown) / q11EdgeS000G023082P08LogDown)) + ((q11EdgeS000G023082P08LogK : Rat) * L2.hi))) = N3.frac (319365346837) 1099511627776 := root129_rup_cert (319365346837 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082P08LogPositive.lo = N3.frac (319365343397) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G023082P08LogPositive.hi = N3.frac (319365346837) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319365343397 : Int) * 1099511627776 = (319365343397 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogK : Rat) * L2.lo))) = q11EdgeS000G023082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319365346837 : Int) * 1099511627776 = (319365346837 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082P08LogY * q11EdgeS000G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P08LogY) * q11EdgeS000G023082P08LogP6) / ((1 : Rat) - (q11EdgeS000G023082P08LogY ^ 2))))) + ((q11EdgeS000G023082P08LogUp - q11EdgeS000G023082P08LogDown) / q11EdgeS000G023082P08LogDown)) + ((q11EdgeS000G023082P08LogK : Rat) * L2.hi))) = q11EdgeS000G023082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082P08LogValue : QI := ⟨((319365343397 : Rat) / 1099511627776), ((319365346837 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P08LogValue_exact : logI q11EdgeS000G023082P08LogArgument = q11EdgeS000G023082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P08LogArgument q11EdgeS000G023082P08LogK q11EdgeS000G023082P08LogPositive q11EdgeS000G023082P08LogValue q11EdgeS000G023082P08LogK_exact q11EdgeS000G023082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08LogArgument = N3.frac (2090488928928101859314541544711087619745361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (2090488928928101859314541544711087619745361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090488928928101859314541544711087619745360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P08LogPositive.lo = N3.frac (319365343397) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082P08LogPositive.hi = N3.frac (319365346837) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P08LogValue.lo = N3.frac (319365343397) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082P08LogValue.hi = N3.frac (319365346837) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319365343397 : Int) * 1099511627776 = (319365343397 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082P08LogPositive.lo = q11EdgeS000G023082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319365346837 : Int) * 1099511627776 = (319365346837 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P08LogPositive.hi = q11EdgeS000G023082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P08AtanMagnitude : Rat := ((1444931265322138666231 : Rat) / 51600071925000000000)
def q11EdgeS000G023082P08AtanReduced : Rat := ((51600071925000000000 : Rat) / 1444931265322138666231)
def q11EdgeS000G023082P08AtanRatio : Rat := ((51600071925000000000 : Rat) / 1444931265322138666231)
def q11EdgeS000G023082P08AtanDown : Rat := ((19632379905 : Rat) / 549755813888)
def q11EdgeS000G023082P08AtanUp : Rat := ((39264759811 : Rat) / 1099511627776)
def q11EdgeS000G023082P08AtanIndex : Nat := 0
theorem q11EdgeS000G023082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P08AtanArgument = q11EdgeS000G023082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P08AtanArgument = N3.frac (1444931265322138666231) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (1444931265322138666231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444931265322138666231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P08AtanMagnitude = N3.frac (1444931265322138666231) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444931265322138666231 : Int) * 51600071925000000000 = (1444931265322138666231 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082P08AtanArgument = q11EdgeS000G023082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P08AtanMagnitude = q11EdgeS000G023082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P08AtanMagnitude = N3.frac (1444931265322138666231) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (1444931265322138666231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393331193397138666230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (1444931265322138666231 : Int) = (51600071925000000000 : Int) * 1 * (1444931265322138666231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P08AtanMagnitude) = N3.frac (51600071925000000000) (1444931265322138666231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P08AtanReduced = N3.frac (51600071925000000000) (1444931265322138666231) := rfl
  have hInt14 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 1444931265322138666231 = (51600071925000000000 : Int) * 1444931265322138666231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P08AtanMagnitude) = q11EdgeS000G023082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P08AtanIndex_exact : atIdx q11EdgeS000G023082P08AtanReduced = q11EdgeS000G023082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P08AtanReduced = N3.frac (51600071925000000000) (1444931265322138666231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1444931265322138666231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444931265322138666230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 1444931265322138666231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032130689922138666230 rfl
  have hBridge13 : q11EdgeS000G023082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P08AtanIndex]
theorem q11EdgeS000G023082P08AtanRatio_exact : (q11EdgeS000G023082P08AtanReduced - (q11EdgeS000G023082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P08AtanReduced * ((q11EdgeS000G023082P08AtanIndex : Rat) / 4)) = q11EdgeS000G023082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P08AtanReduced = N3.frac (51600071925000000000) (1444931265322138666231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 1444931265322138666231) * (1444931265322138666231 : Int) = (51600071925000000000 : Int) * 1444931265322138666231 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P08AtanReduced - ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (1444931265322138666231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1444931265322138666231 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P08AtanReduced * ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P08AtanReduced * ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (1444931265322138666231 : Int) = (51600071925000000000 : Int) * 1444931265322138666231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P08AtanReduced - ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P08AtanReduced * ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (1444931265322138666231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P08AtanRatio = N3.frac (51600071925000000000) (1444931265322138666231) := rfl
  have hInt35 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1444931265322138666231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 1444931265322138666231 = (51600071925000000000 : Int) * 1444931265322138666231 := rfl
  have hBridge38 : ((q11EdgeS000G023082P08AtanReduced - ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P08AtanReduced * ((q11EdgeS000G023082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P08AtanDown_exact : rdn q11EdgeS000G023082P08AtanRatio = q11EdgeS000G023082P08AtanDown := by
  have hBridge1 : q11EdgeS000G023082P08AtanRatio = N3.frac (51600071925000000000) (1444931265322138666231) := rfl
  have hInt2 : 0 < (1444931265322138666231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39264759810 : Int) * 1444931265322138666231 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782270783726027023890 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((39264759810 : Int)+1) * 1444931265322138666231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662660481596111642340 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P08AtanRatio) = N3.frac (39264759810) 1099511627776 := root129_rdn_cert (39264759810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39264759810 : Int) * 549755813888 = (19632379905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P08AtanRatio) = q11EdgeS000G023082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P08AtanUp_exact : rup q11EdgeS000G023082P08AtanRatio = q11EdgeS000G023082P08AtanUp := by
  have hBridge1 : q11EdgeS000G023082P08AtanRatio = N3.frac (51600071925000000000) (1444931265322138666231) := rfl
  have hInt2 : 0 < (1444931265322138666231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39264759811 : Int)-1) * 1444931265322138666231 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782270783726027023889 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (39264759811 : Int) * 1444931265322138666231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662660481596111642341 rfl
  have hBridge5 : (rup q11EdgeS000G023082P08AtanRatio) = N3.frac (39264759811) 1099511627776 := root129_rup_cert (39264759811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P08AtanUp = N3.frac (39264759811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39264759811 : Int) * 1099511627776 = (39264759811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P08AtanRatio) = q11EdgeS000G023082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P08AtanH0 : Rat := ((194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G023082P08AtanH1 : Rat := ((641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G023082P08AtanH2 : Rat := ((2123803425396783774452024996524967482243383593782753240452178482833379293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G023082P08AtanH3 : Rat := ((1003786785972651159862755209077257359518485028871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G023082P08AtanH4 : Rat := ((3321077130873622000160759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G023082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P08AtanP1 : Rat := ((385430340734247809025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G023082P08AtanP2 : Rat := ((148556547558518365892641482058012871450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G023082P08AtanP3 : Rat := ((57258200743783223223405533059619097338515485770370379716890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G023082P08AtanP4 : Rat := ((22069047822506329058129547606388239705764645697592221553138272906446741191812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G023082P08AtanP5 : Rat := ((8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G023082P08AtanP6 : Rat := ((3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G023082P08AtanH6_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 6 0 = q11EdgeS000G023082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P08AtanH5_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 5 1 = q11EdgeS000G023082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-385430340734247809025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH6)) = q11EdgeS000G023082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P08AtanDown ^ 2) 5 0 q11EdgeS000G023082P08AtanH6 q11EdgeS000G023082P08AtanH5 q11EdgeS000G023082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21dbf2381d6e99af : q11EdgeS000G023082P08AtanH4 = N3.frac (3321077130873622000160759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanH4_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 4 2 = q11EdgeS000G023082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH4 = N3.frac (3321077130873622000160759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21dbf2381d6e99af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-385430340734247809025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-385430340734247809025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH5) = N3.frac (-385430340734247809025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-385430340734247809025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321077130873622000160759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH5)) = N3.frac (3321077130873622000160759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321077130873622000160759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321077130873622000160759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH5)) = q11EdgeS000G023082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P08AtanDown ^ 2) 4 1 q11EdgeS000G023082P08AtanH5 q11EdgeS000G023082P08AtanH4 q11EdgeS000G023082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a37a8d1c0933129 : q11EdgeS000G023082P08AtanH3 = N3.frac (1003786785972651159862755209077257359518485028871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanH3_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 3 3 = q11EdgeS000G023082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH3 = N3.frac (1003786785972651159862755209077257359518485028871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a37a8d1c0933129
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P08AtanH4 = N3.frac (3321077130873622000160759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21dbf2381d6e99af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-385430340734247809025 : Int) * (3321077130873622000160759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-142227098906370914611159059312459499281227775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH4) = N3.frac (-142227098906370914611159059312459499281227775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-142227098906370914611159059312459499281227775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003786785972651159862755209077257359518485028871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH4)) = N3.frac (1003786785972651159862755209077257359518485028871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003786785972651159862755209077257359518485028871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003786785972651159862755209077257359518485028871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH4)) = q11EdgeS000G023082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P08AtanDown ^ 2) 3 2 q11EdgeS000G023082P08AtanH4 q11EdgeS000G023082P08AtanH3 q11EdgeS000G023082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3087914509733bf2 : q11EdgeS000G023082P08AtanH2 = N3.frac (2123803425396783774452024996524967482243383593782753240452178482833379293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanH2_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 2 4 = q11EdgeS000G023082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH2 = N3.frac (2123803425396783774452024996524967482243383593782753240452178482833379293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3087914509733bf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P08AtanH3 = N3.frac (1003786785972651159862755209077257359518485028871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a37a8d1c0933129
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-385430340734247809025 : Int) * (1003786785972651159862755209077257359518485028871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-386889882941974415575961811271271422311593929145163707575795619360775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH3) = N3.frac (-386889882941974415575961811271271422311593929145163707575795619360775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-386889882941974415575961811271271422311593929145163707575795619360775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123803425396783774452024996524967482243383593782753240452178482833379293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH3)) = N3.frac (2123803425396783774452024996524967482243383593782753240452178482833379293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123803425396783774452024996524967482243383593782753240452178482833379293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123803425396783774452024996524967482243383593782753240452178482833379293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH3)) = q11EdgeS000G023082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P08AtanDown ^ 2) 2 3 q11EdgeS000G023082P08AtanH3 q11EdgeS000G023082P08AtanH2 q11EdgeS000G023082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03708b82231d58bd : q11EdgeS000G023082P08AtanH1 = N3.frac (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanH1_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 1 5 = q11EdgeS000G023082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH1 = N3.frac (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03708b82231d58bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P08AtanH2 = N3.frac (2123803425396783774452024996524967482243383593782753240452178482833379293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3087914509733bf2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-385430340734247809025 : Int) * (2123803425396783774452024996524967482243383593782753240452178482833379293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-163715655580649003398181167154437231768600382769736692628240417002676919111721388004410703865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH2) = N3.frac (-163715655580649003398181167154437231768600382769736692628240417002676919111721388004410703865) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-163715655580649003398181167154437231768600382769736692628240417002676919111721388004410703865 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH2)) = N3.frac (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH2)) = q11EdgeS000G023082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P08AtanDown ^ 2) 1 4 q11EdgeS000G023082P08AtanH2 q11EdgeS000G023082P08AtanH1 q11EdgeS000G023082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bedda1404b5bf409 : q11EdgeS000G023082P08AtanH0 = N3.frac (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanH0_exact : hsum (-q11EdgeS000G023082P08AtanDown ^ 2) 0 6 = q11EdgeS000G023082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge8 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (-385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P08AtanH0 = N3.frac (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bedda1404b5bf409
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P08AtanH1 = N3.frac (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03708b82231d58bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-385430340734247809025 : Int) * (641973703681344288710183079057347285275038918466777755882748887351768996137623126272580833099797 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-82478714450775855411438548791823070888706950133203799853387361098376233038358562741025743671983801092238382140755975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH1) = N3.frac (-82478714450775855411438548791823070888706950133203799853387361098376233038358562741025743671983801092238382140755975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-82478714450775855411438548791823070888706950133203799853387361098376233038358562741025743671983801092238382140755975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH1)) = N3.frac (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P08AtanDown ^ 2)) * q11EdgeS000G023082P08AtanH1)) = q11EdgeS000G023082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P08AtanDown ^ 2) 0 5 q11EdgeS000G023082P08AtanH1 q11EdgeS000G023082P08AtanH0 q11EdgeS000G023082P08AtanH1_exact hBridge33
theorem q11EdgeS000G023082P08AtanP0_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9cebdb2f64271f2 : q11EdgeS000G023082P08AtanP1 = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanP1_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP1 = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f9cebdb2f64271f2
  have hBridge2 : q11EdgeS000G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge10 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (385430340734247809025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08AtanP0 * (q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385430340734247809025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (385430340734247809025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P08AtanP0 * (q11EdgeS000G023082P08AtanDown ^ 2)) = q11EdgeS000G023082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08AtanDown ^ 2) 0 q11EdgeS000G023082P08AtanP0 q11EdgeS000G023082P08AtanP1 q11EdgeS000G023082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b182a6d37a9b4017 : q11EdgeS000G023082P08AtanP2 = N3.frac (148556547558518365892641482058012871450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanP2_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP2 = N3.frac (148556547558518365892641482058012871450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b182a6d37a9b4017
  have hBridge2 : q11EdgeS000G023082P08AtanP1 = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f9cebdb2f64271f2
  have hBridge3 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge10 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385430340734247809025 : Int) * (385430340734247809025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (148556547558518365892641482058012871450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08AtanP1 * (q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (148556547558518365892641482058012871450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148556547558518365892641482058012871450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (148556547558518365892641482058012871450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P08AtanP1 * (q11EdgeS000G023082P08AtanDown ^ 2)) = q11EdgeS000G023082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08AtanDown ^ 2) 1 q11EdgeS000G023082P08AtanP1 q11EdgeS000G023082P08AtanP2 q11EdgeS000G023082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2b825f85254d264 : q11EdgeS000G023082P08AtanP3 = N3.frac (57258200743783223223405533059619097338515485770370379716890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanP3_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP3 = N3.frac (57258200743783223223405533059619097338515485770370379716890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e2b825f85254d264
  have hBridge2 : q11EdgeS000G023082P08AtanP2 = N3.frac (148556547558518365892641482058012871450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b182a6d37a9b4017
  have hBridge3 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge10 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148556547558518365892641482058012871450625 : Int) * (385430340734247809025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (57258200743783223223405533059619097338515485770370379716890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08AtanP2 * (q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (57258200743783223223405533059619097338515485770370379716890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57258200743783223223405533059619097338515485770370379716890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (57258200743783223223405533059619097338515485770370379716890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P08AtanP2 * (q11EdgeS000G023082P08AtanDown ^ 2)) = q11EdgeS000G023082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08AtanDown ^ 2) 2 q11EdgeS000G023082P08AtanP2 q11EdgeS000G023082P08AtanP3 q11EdgeS000G023082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1f1f8aa5dfab1782 : q11EdgeS000G023082P08AtanP4 = N3.frac (22069047822506329058129547606388239705764645697592221553138272906446741191812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanP4_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP4 = N3.frac (22069047822506329058129547606388239705764645697592221553138272906446741191812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1f1f8aa5dfab1782
  have hBridge2 : q11EdgeS000G023082P08AtanP3 = N3.frac (57258200743783223223405533059619097338515485770370379716890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e2b825f85254d264
  have hBridge3 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge10 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57258200743783223223405533059619097338515485770370379716890625 : Int) * (385430340734247809025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (22069047822506329058129547606388239705764645697592221553138272906446741191812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08AtanP3 * (q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (22069047822506329058129547606388239705764645697592221553138272906446741191812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22069047822506329058129547606388239705764645697592221553138272906446741191812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (22069047822506329058129547606388239705764645697592221553138272906446741191812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P08AtanP3 * (q11EdgeS000G023082P08AtanDown ^ 2)) = q11EdgeS000G023082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08AtanDown ^ 2) 3 q11EdgeS000G023082P08AtanP3 q11EdgeS000G023082P08AtanP4 q11EdgeS000G023082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aad61ca1fab09002 : q11EdgeS000G023082P08AtanP5 = N3.frac (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanP5_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP5 = N3.frac (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aad61ca1fab09002
  have hBridge2 : q11EdgeS000G023082P08AtanP4 = N3.frac (22069047822506329058129547606388239705764645697592221553138272906446741191812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1f1f8aa5dfab1782
  have hBridge3 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge10 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22069047822506329058129547606388239705764645697592221553138272906446741191812890625 : Int) * (385430340734247809025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08AtanP4 * (q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P08AtanP4 * (q11EdgeS000G023082P08AtanDown ^ 2)) = q11EdgeS000G023082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08AtanDown ^ 2) 4 q11EdgeS000G023082P08AtanP4 q11EdgeS000G023082P08AtanP5 q11EdgeS000G023082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0fc83d89d0c03a2d : q11EdgeS000G023082P08AtanP6 = N3.frac (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanP6_exact : (q11EdgeS000G023082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P08AtanP6 = N3.frac (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0fc83d89d0c03a2d
  have hBridge2 : q11EdgeS000G023082P08AtanP5 = N3.frac (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aad61ca1fab09002
  have hBridge3 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19632379905 : Int) * (19632379905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (385430340734247809025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P08AtanDown ^ 2) = (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanDown) := pow_two q11EdgeS000G023082P08AtanDown
  have hBridge10 : (q11EdgeS000G023082P08AtanDown ^ 2) = N3.frac (385430340734247809025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8506080621909024071969970493103717596399365448686708900343893986618715143883486167916394709158212890625 : Int) * (385430340734247809025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P08AtanP5 * (q11EdgeS000G023082P08AtanDown ^ 2)) = N3.frac (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P08AtanP5 * (q11EdgeS000G023082P08AtanDown ^ 2)) = q11EdgeS000G023082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P08AtanDown ^ 2) 5 q11EdgeS000G023082P08AtanP5 q11EdgeS000G023082P08AtanP6 q11EdgeS000G023082P08AtanP5_exact hBridge19
def q11EdgeS000G023082P08AtanSeries : QI := ⟨((14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Rat) / (1001 * 2 ^ 507)), ((14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G023082P08AtanShifted : QI := ⟨((14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Rat) / (1001 * 2 ^ 507)), ((14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G023082P08AtanPositive : QI := ⟨((61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G023082P08AtanValue : QI := ⟨((1687860744821 : Rat) / 1099511627776), ((1687860744823 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f7647d088b0bcb79 : q11EdgeS000G023082P08AtanSeries.lo = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_776a6d2b2dc46b4d : q11EdgeS000G023082P08AtanSeries.hi = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanSeries_exact : atser q11EdgeS000G023082P08AtanRatio = q11EdgeS000G023082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P08AtanRatio q11EdgeS000G023082P08AtanDown q11EdgeS000G023082P08AtanUp q11EdgeS000G023082P08AtanH0 q11EdgeS000G023082P08AtanP6 q11EdgeS000G023082P08AtanSeries
    q11EdgeS000G023082P08AtanDown_exact q11EdgeS000G023082P08AtanUp_exact q11EdgeS000G023082P08AtanH0_exact q11EdgeS000G023082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08AtanDown = N3.frac (19632379905) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082P08AtanUp = N3.frac (39264759811) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P08AtanH0 = N3.frac (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bedda1404b5bf409
  have hBridge7 : q11EdgeS000G023082P08AtanP6 = N3.frac (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0fc83d89d0c03a2d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19632379905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19632379905 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (19632379905 : Int) * (194090607821381217702699671064715905760544248174720517379795802535024540656899895330308478360400880476802824354091233273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (3810460548741720447770911286461038502787182639728716014398306366691963850674377004679351508013861593617090587496505332645512579065 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanH0) = N3.frac (3810460548741720447770911286461038502787182639728716014398306366691963850674377004679351508013861593617090587496505332645512579065) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19632379905 : Int) * (3278501552415377657154280534666868278599493717910144074539075249901878056981825256542350452996557172802496479525918212890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) = N3.frac (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) / (13 : Rat)) = N3.frac (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3810460548741720447770911286461038502787182639728716014398306366691963850674377004679351508013861593617090587496505332645512579065 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanH0) - ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) / (13 : Rat))) = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3810460548741720447770911286461038502787182639728716014398306366691963850674377004679351508013861593617090587496505332645512579065 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (64364787996150964529301676653526480662058642010672851124635763073456483987650431116763510814877256073511344418477880649427418212890625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (14971333461489580615826789584144581868854110619519681374444888300021922828368751320465069616330948565462040720791137842239447327436834330976387635759945805 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanH0) + ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) / (13 : Rat))) = N3.frac (14971333461489580615826789584144581868854110619519681374444888300021922828368751320465069616330948565462040720791137842239447327436834330976387635759945805) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39264759811 : Int) * 549755813888 - (19632379905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G023082P08AtanUp - q11EdgeS000G023082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((14971333461489580615826789584144581868854110619519681374444888300021922828368751320465069616330948565462040720791137842239447327436834330976387635759945805 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanH0) + ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P08AtanUp - q11EdgeS000G023082P08AtanDown)) = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P08AtanSeries.lo = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7647d088b0bcb79
  have hBridge52 : q11EdgeS000G023082P08AtanSeries.hi = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_776a6d2b2dc46b4d
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanH0) - ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) / (13 : Rat))) = q11EdgeS000G023082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanH0) + ((q11EdgeS000G023082P08AtanDown * q11EdgeS000G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P08AtanUp - q11EdgeS000G023082P08AtanDown)) = q11EdgeS000G023082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_94df52acdb0e2911 : q11EdgeS000G023082P08AtanShifted.lo = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af79b352b104c84c : q11EdgeS000G023082P08AtanShifted.hi = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanShifted_exact : atanS q11EdgeS000G023082P08AtanReduced = q11EdgeS000G023082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P08AtanReduced q11EdgeS000G023082P08AtanRatio q11EdgeS000G023082P08AtanIndex q11EdgeS000G023082P08AtanSeries q11EdgeS000G023082P08AtanShifted
    q11EdgeS000G023082P08AtanIndex_exact q11EdgeS000G023082P08AtanRatio_exact q11EdgeS000G023082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08AtanSeries.lo = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7647d088b0bcb79
  have hBridge5 : q11EdgeS000G023082P08AtanSeries.hi = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_776a6d2b2dc46b4d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P08AtanSeries.lo) = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P08AtanSeries.hi) = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P08AtanShifted.lo = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94df52acdb0e2911
  have hBridge17 : q11EdgeS000G023082P08AtanShifted.hi = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af79b352b104c84c
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P08AtanSeries.lo) = q11EdgeS000G023082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P08AtanSeries.hi) = q11EdgeS000G023082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9e4cc737b0f2783b : q11EdgeS000G023082P08AtanPositive.lo = N3.frac (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b395ebd1fb6d12d : q11EdgeS000G023082P08AtanPositive.hi = N3.frac (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P08AtanPositive_exact : atanP q11EdgeS000G023082P08AtanMagnitude = q11EdgeS000G023082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P08AtanMagnitude q11EdgeS000G023082P08AtanReduced q11EdgeS000G023082P08AtanShifted q11EdgeS000G023082P08AtanPositive
    q11EdgeS000G023082P08AtanReduced_exact q11EdgeS000G023082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08AtanMagnitude = N3.frac (1444931265322138666231) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (1444931265322138666231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393331193397138666230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P08AtanShifted.lo = N3.frac (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94df52acdb0e2911
  have hBridge24 : q11EdgeS000G023082P08AtanShifted.hi = N3.frac (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af79b352b104c84c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (14971333461871034509731368224722338073324686726948190498078632943821973623850318350562553183926215461112255010724119624228281315415147737184269419645638733 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P08AtanShifted.hi) = N3.frac (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (14971333461489580605914612232737333331341652414876603352487857430378303755174843807152771082232782173480460055300040406918700286991240710964565230974789555 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P08AtanShifted.lo) = N3.frac (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P08AtanPositive.lo = N3.frac (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e4cc737b0f2783b
  have hBridge46 : q11EdgeS000G023082P08AtanPositive.hi = N3.frac (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b395ebd1fb6d12d
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P08AtanShifted.hi) = q11EdgeS000G023082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P08AtanShifted.lo) = q11EdgeS000G023082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P08AtanValue_exact : atanI q11EdgeS000G023082P08AtanArgument = q11EdgeS000G023082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P08AtanArgument q11EdgeS000G023082P08AtanMagnitude q11EdgeS000G023082P08AtanPositive q11EdgeS000G023082P08AtanValue
    q11EdgeS000G023082P08AtanMagnitude_exact q11EdgeS000G023082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08AtanArgument = N3.frac (1444931265322138666231) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (1444931265322138666231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444931265322138666231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P08AtanPositive.lo = N3.frac (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e4cc737b0f2783b
  have hBridge10 : q11EdgeS000G023082P08AtanPositive.hi = N3.frac (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b395ebd1fb6d12d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687860744821 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36962977370393633848277182794342054722839603006021013065559029986983617469883527640454958703840304900734587577177387300712677077106347582874441618929331749133473697234944 rfl
  have hInt13 : (61401467655277759800863241139634884328990646148512516915390910881188628184600732145444447665276370820263533829147903819094383953083410123078665636377490118913991074577219 : Int) * 1099511627776 < ((1687860744821 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3035362455095111413968946191551826519456035276316729296169176305304345545266365297022499333491605027342042925894971477122118745677237359097993148123468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P08AtanPositive.lo) = N3.frac (1687860744821) 1099511627776 := root129_rdn_cert (1687860744821 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687860744823 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36962978629653960340501577431708638558196808536757124716492140190044547462410521660100569629277928100201598316098907615432469491503108094481365153533703023354471207927807 rfl
  have hInt17 : (61401467655314138080159526859604403855433010284201987231940864825759236218296911566437002259032295426059605178041235962548623328554848255375327884216884230185437721068733 : Int) * 1099511627776 ≤ (1687860744823 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3035361195834784921744551554185242684098829745580617645236066102243415552739371277376888408053981827875032186973451162402326331280476847491069613519096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G023082P08AtanPositive.hi) = N3.frac (1687860744823) 1099511627776 := root129_rup_cert (1687860744823 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P08AtanValue.lo = N3.frac (1687860744821) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082P08AtanValue.hi = N3.frac (1687860744823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687860744821 : Int) * 1099511627776 = (1687860744821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P08AtanPositive.lo) = q11EdgeS000G023082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687860744823 : Int) * 1099511627776 = (1687860744823 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P08AtanPositive.hi) = q11EdgeS000G023082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P08 : EV := ⟨⟨((-508192668167 : Rat) / 549755813888), ((-1016385334345 : Rat) / 1099511627776)⟩, ⟨((319365343397 : Rat) / 2199023255552), ((319365346837 : Rat) / 2199023255552)⟩, ⟨((1687860744821 : Rat) / 1099511627776), ((1687860744823 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082P08AtU_exact : edge q11EdgeS000G023082P08U q11EdgeS000G023082Y = q11EdgeS000G023082P08 := by
  refine q11Edge082_exact q11EdgeS000G023082P08U q11EdgeS000G023082Y q11EdgeS000G023082P08LogArgument q11EdgeS000G023082P08AtanArgument q11EdgeS000G023082P08LogValue q11EdgeS000G023082P08AtanValue q11EdgeS000G023082P08
    q11EdgeS000G023082P08LogArgument_exact q11EdgeS000G023082P08AtanArgument_exact q11EdgeS000G023082P08LogValue_exact q11EdgeS000G023082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P08U = N3.frac (1444931265322138666231) (1250406181029753845000) := rfl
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
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (1444931265322138666231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444931265322138666231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P08LogValue.lo = N3.frac (319365343397) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082P08LogValue.hi = N3.frac (319365346837) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319365343397 : Int) * (2199023255552 : Int) = (319365343397 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) = N3.frac (319365343397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319365346837 : Int) * (2199023255552 : Int) = (319365346837 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) = N3.frac (319365346837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P08AtanValue.lo = N3.frac (1687860744821) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082P08AtanValue.hi = N3.frac (1687860744823) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319365343397 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879657912155 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879657912155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1444931265322138666231 : Int) * (-1879657912155 : Int) * (549934454194078552801817919488000 : Int) = (-543195297076578703773431572587561 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) - (1 : Rat))) = N3.frac (-543195297076578703773431572587561) (549934454194078552801817919488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1687860744821 : Int) * (4296362923391238693764202496 : Int) = (272167924475461472657578125 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.lo) = N3.frac (272167924475461472657578125) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-543195297076578703773431572587561 : Int) * 4296362923391238693764202496 + (272167924475461472657578125 : Int) * 549934454194078552801817919488000) * (549934454194078552801817919488000 : Int) = (-508357802743719635273261572587561 : Int) * 549934454194078552801817919488000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.lo)) = N3.frac (-508357802743719635273261572587561) (549934454194078552801817919488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319365346837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879657908715 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879657908715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1444931265322138666231 : Int) * (-1879657908715 : Int) * (549934454194078552801817919488000 : Int) = (-543195296082465993231800170220633 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) - (1 : Rat))) = N3.frac (-543195296082465993231800170220633) (549934454194078552801817919488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1687860744823 : Int) * (4296362923391238693764202496 : Int) = (272167924475783973107109375 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.hi) = N3.frac (272167924475783973107109375) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-543195296082465993231800170220633 : Int) * 4296362923391238693764202496 + (272167924475783973107109375 : Int) * 549934454194078552801817919488000) * (549934454194078552801817919488000 : Int) = (-508357801749565644674090170220633 : Int) * 549934454194078552801817919488000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.hi)) = N3.frac (-508357801749565644674090170220633) (549934454194078552801817919488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549934454194078552801817919488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1016385336334 : Int) * 549934454194078552801817919488000 ≤ (-508357802743719635273261572587561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325351660414825901060237677297664 rfl
  have hInt80 : (-508357802743719635273261572587561 : Int) * 1099511627776 < ((-1016385336334 : Int)+1) * 549934454194078552801817919488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224582793779252651741580242190335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.lo))) = N3.frac (-1016385336334) 1099511627776 := root129_rdn_cert (-1016385336334 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549934454194078552801817919488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1016385334345 : Int)-1) * 549934454194078552801817919488000 < (-508357801749565644674090170220633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139529186287813104335878243745791 rfl
  have hInt84 : (-508357801749565644674090170220633 : Int) * 1099511627776 ≤ (-1016385334345 : Int) * 549934454194078552801817919488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410405267906265448465939675742208 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.hi))) = N3.frac (-1016385334345) 1099511627776 := root129_rup_cert (-1016385334345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P08.g.lo = N3.frac (-508192668167) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1016385336334 : Int) * 549755813888 = (-508192668167 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.lo))) = q11EdgeS000G023082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P08.g.hi = N3.frac (-1016385334345) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1016385334345 : Int) * 1099511627776 = (-1016385334345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P08AtanValue.hi))) = q11EdgeS000G023082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P08.l.lo = N3.frac (319365343397) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319365343397 : Int) * 2199023255552 = (319365343397 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.lo) = q11EdgeS000G023082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P08.l.hi = N3.frac (319365346837) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319365346837 : Int) * 2199023255552 = (319365346837 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P08LogValue.hi) = q11EdgeS000G023082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P08.a.lo = N3.frac (1687860744821) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687860744821 : Int) * 1099511627776 = (1687860744821 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082P08AtanValue.lo = q11EdgeS000G023082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P08.a.hi = N3.frac (1687860744823) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687860744823 : Int) * 1099511627776 = (1687860744823 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082P08AtanValue.hi = q11EdgeS000G023082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P08_exact : edge (q11EdgeS000G023082X - pinnedEdge 8) q11EdgeS000G023082Y = q11EdgeS000G023082P08 := by
  rw [q11EdgeS000G023082P08U_exact]
  exact q11EdgeS000G023082P08AtU_exact

end Li2Lean.P0.Q11Data
end
