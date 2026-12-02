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
def q11EdgeS000G023082P00U : Rat := ((2695337446351892511231 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082P00LogArgument : Rat := ((7267506517129406214305233051512459461135361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082P00AtanArgument : Rat := ((299481938483543612359 : Rat) / 5733341325000000000)
theorem q11EdgeS000G023082P00U_exact : q11EdgeS000G023082X - pinnedEdge 0 = q11EdgeS000G023082P00U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (8 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (2695337446351892511231 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 0) = N3.frac (2695337446351892511231) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P00U = N3.frac (2695337446351892511231) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695337446351892511231 : Int) * 1250406181029753845000 = (2695337446351892511231 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 0) = q11EdgeS000G023082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P00LogArgument_exact : q11EdgeS000G023082P00U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P00LogArgument := by
  have hBridge1 : q11EdgeS000G023082P00U = N3.frac (2695337446351892511231) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695337446351892511231 : Int) * (2695337446351892511231 : Int) * (1563515617557413544393917181292284025000000 : Int) = (7264843949706741041099608051512459461135361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082P00U * q11EdgeS000G023082P00U) = N3.frac (7264843949706741041099608051512459461135361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00U ^ 2) = (q11EdgeS000G023082P00U * q11EdgeS000G023082P00U) := pow_two q11EdgeS000G023082P00U
  have hBridge8 : (q11EdgeS000G023082P00U ^ 2) = N3.frac (7264843949706741041099608051512459461135361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7264843949706741041099608051512459461135361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (7267506517129406214305233051512459461135361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P00U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (7267506517129406214305233051512459461135361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P00LogArgument = N3.frac (7267506517129406214305233051512459461135361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7267506517129406214305233051512459461135361 : Int) * 1563515617557413544393917181292284025000000 = (7267506517129406214305233051512459461135361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P00U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P00AtanArgument_exact : q11EdgeS000G023082P00U / q11EdgeS000G023082Y = q11EdgeS000G023082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P00U = N3.frac (2695337446351892511231) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5733341325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695337446351892511231 : Int) * 250081236205950769 * (5733341325000000000 : Int) = (299481938483543612359 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P00U / q11EdgeS000G023082Y) = N3.frac (299481938483543612359) (5733341325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P00AtanArgument = N3.frac (299481938483543612359) (5733341325000000000) := rfl
  have hInt10 : (5733341325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5733341325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (299481938483543612359 : Int) * 5733341325000000000 = (299481938483543612359 : Int) * 5733341325000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P00U / q11EdgeS000G023082Y) = q11EdgeS000G023082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P00LogK : Int := 2
def q11EdgeS000G023082P00LogDown : Rat := ((638841389781 : Rat) / 549755813888)
def q11EdgeS000G023082P00LogUp : Rat := ((1277682779563 : Rat) / 1099511627776)
def q11EdgeS000G023082P00LogY : Rat := ((89085575893 : Rat) / 1188597203669)
theorem q11EdgeS000G023082P00LogK_exact : logRed q11EdgeS000G023082P00LogArgument = q11EdgeS000G023082P00LogK := by
  have hBridge1 : q11EdgeS000G023082P00LogArgument = N3.frac (7267506517129406214305233051512459461135361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (163116751258513411943183643748902641098241 : Int) * 7267506517129406214305233051512459461135361 + (-758196489700680426032510134336172270530472 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P00LogArgument.num = (7267506517129406214305233051512459461135361 : Int) ∧ q11EdgeS000G023082P00LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (163116751258513411943183643748902641098241) (-758196489700680426032510134336172270530472) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7267506517129406214305233051512459461135361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7267506517129406214305233051512459461135361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7267506517129406214305233051512459461135361 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7267506517129406214305233051512459461135361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (7267506517129406214305233051512459461135361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P00LogArgument / pow2z (2 : Int)) = N3.frac (7267506517129406214305233051512459461135361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6254062470229654177575668725169136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254062470229654177575668725169136099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7267506517129406214305233051512459461135361 : Int) * 3 ≤ (4 : Int) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3213730329530398067386975746139166016593917 rfl
  have hBridge42 : (q11EdgeS000G023082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6254062470229654177575668725169136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254062470229654177575668725169136099999999 rfl
  have hInt45 : (2 : Int) * 6254062470229654177575668725169136100000000 ≤ (7267506517129406214305233051512459461135361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9294394610928910287764361704199106183406083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7267506517129406214305233051512459461135361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G023082P00LogDown_exact : rdn (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK) = q11EdgeS000G023082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogArgument = N3.frac (7267506517129406214305233051512459461135361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7267506517129406214305233051512459461135361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (7267506517129406214305233051512459461135361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK) = N3.frac (7267506517129406214305233051512459461135361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254062470229654177575668725169136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277682779562 : Int) * 6254062470229654177575668725169136100000000 ≤ (7267506517129406214305233051512459461135361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4229427444171142028485080035876193983387136 rfl
  have hInt18 : (7267506517129406214305233051512459461135361 : Int) * 1099511627776 < ((1277682779562 : Int)+1) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024635026058512149090588689292942116612863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK)) = N3.frac (1277682779562) 1099511627776 := root129_rdn_cert (1277682779562 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P00LogDown = N3.frac (638841389781) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277682779562 : Int) * 549755813888 = (638841389781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK)) = q11EdgeS000G023082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P00LogUp_exact : rup (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK) = q11EdgeS000G023082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogArgument = N3.frac (7267506517129406214305233051512459461135361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7267506517129406214305233051512459461135361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (7267506517129406214305233051512459461135361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK) = N3.frac (7267506517129406214305233051512459461135361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254062470229654177575668725169136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277682779563 : Int)-1) * 6254062470229654177575668725169136100000000 < (7267506517129406214305233051512459461135361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4229427444171142028485080035876193983387135 rfl
  have hInt18 : (7267506517129406214305233051512459461135361 : Int) * 1099511627776 ≤ (1277682779563 : Int) * 6254062470229654177575668725169136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2024635026058512149090588689292942116612864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK)) = N3.frac (1277682779563) 1099511627776 := root129_rup_cert (1277682779563 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P00LogUp = N3.frac (1277682779563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277682779563 : Int) * 1099511627776 = (1277682779563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P00LogArgument / pow2z q11EdgeS000G023082P00LogK)) = q11EdgeS000G023082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P00LogY_exact : logCoordinate q11EdgeS000G023082P00LogDown = q11EdgeS000G023082P00LogY := by
  have hBridge1 : q11EdgeS000G023082P00LogDown = N3.frac (638841389781) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638841389781 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89085575893 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P00LogDown - (1 : Rat)) = N3.frac (89085575893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638841389781 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188597203669 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P00LogDown + (1 : Rat)) = N3.frac (1188597203669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89085575893 : Int) * 549755813888 * (1188597203669 : Int) = (89085575893 : Int) * 549755813888 * (1188597203669 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P00LogDown - (1 : Rat)) / (q11EdgeS000G023082P00LogDown + (1 : Rat))) = N3.frac (89085575893) (1188597203669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P00LogDown = ((q11EdgeS000G023082P00LogDown - (1 : Rat)) / (q11EdgeS000G023082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P00LogDown = N3.frac (89085575893) (1188597203669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt23 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89085575893 : Int) * 1188597203669 = (89085575893 : Int) * 1188597203669 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P00LogDown = q11EdgeS000G023082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P00LogH0 : Rat := ((19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268 : Rat) / 19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465)
def q11EdgeS000G023082P00LogH1 : Rat := ((4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347 : Rat) / 13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065)
def q11EdgeS000G023082P00LogH2 : Rat := ((1961951227253394290091956914496994004629973720889595982443179225609814656608 : Rat) / 9770380202242808518500038960648590006895618541719966624474888769325047631665)
def q11EdgeS000G023082P00LogH3 : Rat := ((198461411735384807973038840288580571773718100901695 : Rat) / 1383158822898767677245368736945861725571249083407653)
def q11EdgeS000G023082P00LogH4 : Rat := ((15611822596757116102404212 : Rat) / 139863567944406860439094539)
def q11EdgeS000G023082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P00LogP1 : Rat := ((7936239832187462747449 : Rat) / 1412763312569766267061561)
def q11EdgeS000G023082P00LogP2 : Rat := ((62983902673998886870676962658817127556007601 : Rat) / 1995900177343099101364168451581330051329363756721)
def q11EdgeS000G023082P00LogP3 : Rat := ((499855357188008412147056592966025951088384572687070503508987359849 : Rat) / 2819734546101820640259751503794686870676946188086570454393907292734501481)
def q11EdgeS000G023082P00LogP4 : Rat := ((3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201 : Rat) / 3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841)
def q11EdgeS000G023082P00LogP5 : Rat := ((31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249 : Rat) / 5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801)
def q11EdgeS000G023082P00LogP6 : Rat := ((249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801 : Rat) / 7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361)
theorem q11EdgeS000G023082P00LogH6_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 6 0 = q11EdgeS000G023082P00LogH6 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P00LogH5_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 5 1 = q11EdgeS000G023082P00LogH5 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7936239832187462747449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1412763312569766267061561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH6)) = q11EdgeS000G023082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 5 0 q11EdgeS000G023082P00LogH6 q11EdgeS000G023082P00LogH5 q11EdgeS000G023082P00LogH6_exact hBridge32
theorem q11EdgeS000G023082P00LogH4_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 4 2 = q11EdgeS000G023082P00LogH4 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH4 = N3.frac (15611822596757116102404212) (139863567944406860439094539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15540396438267428937677171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7936239832187462747449 : Int) * (1 : Int) * (15540396438267428937677171 : Int) = (7936239832187462747449 : Int) * 1412763312569766267061561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH5) = N3.frac (7936239832187462747449) (15540396438267428937677171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15540396438267428937677171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139863567944406860439094539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15540396438267428937677171 + (7936239832187462747449 : Int) * 9) * (139863567944406860439094539 : Int) = (15611822596757116102404212 : Int) * 9 * 15540396438267428937677171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH5)) = N3.frac (15611822596757116102404212) (139863567944406860439094539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139863567944406860439094539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139863567944406860439094539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15611822596757116102404212 : Int) * 139863567944406860439094539 = (15611822596757116102404212 : Int) * 139863567944406860439094539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH5)) = q11EdgeS000G023082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 4 1 q11EdgeS000G023082P00LogH5 q11EdgeS000G023082P00LogH4 q11EdgeS000G023082P00LogH5_exact hBridge32
theorem q11EdgeS000G023082P00LogH3_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 3 3 = q11EdgeS000G023082P00LogH3 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH3 = N3.frac (198461411735384807973038840288580571773718100901695) (1383158822898767677245368736945861725571249083407653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P00LogH4 = N3.frac (15611822596757116102404212) (139863567944406860439094539) := rfl
  have hInt19 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139863567944406860439094539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197594117556966811035052676706551675081607011915379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7936239832187462747449 : Int) * (15611822596757116102404212 : Int) * (197594117556966811035052676706551675081607011915379 : Int) = (123899168345428133998023368861270956015869855188 : Int) * 1412763312569766267061561 * 139863567944406860439094539 := rfl
  have hBridge23 : ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH4) = N3.frac (123899168345428133998023368861270956015869855188) (197594117556966811035052676706551675081607011915379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197594117556966811035052676706551675081607011915379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383158822898767677245368736945861725571249083407653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197594117556966811035052676706551675081607011915379 + (123899168345428133998023368861270956015869855188 : Int) * 7) * (1383158822898767677245368736945861725571249083407653 : Int) = (198461411735384807973038840288580571773718100901695 : Int) * 7 * 197594117556966811035052676706551675081607011915379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH4)) = N3.frac (198461411735384807973038840288580571773718100901695) (1383158822898767677245368736945861725571249083407653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383158822898767677245368736945861725571249083407653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383158822898767677245368736945861725571249083407653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198461411735384807973038840288580571773718100901695 : Int) * 1383158822898767677245368736945861725571249083407653 = (198461411735384807973038840288580571773718100901695 : Int) * 1383158822898767677245368736945861725571249083407653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH4)) = q11EdgeS000G023082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 3 2 q11EdgeS000G023082P00LogH4 q11EdgeS000G023082P00LogH3 q11EdgeS000G023082P00LogH4_exact hBridge32
theorem q11EdgeS000G023082P00LogH2_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 2 4 = q11EdgeS000G023082P00LogH2 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH2 = N3.frac (1961951227253394290091956914496994004629973720889595982443179225609814656608) (9770380202242808518500038960648590006895618541719966624474888769325047631665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P00LogH3 = N3.frac (198461411735384807973038840288580571773718100901695) (1383158822898767677245368736945861725571249083407653) := rfl
  have hInt19 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1383158822898767677245368736945861725571249083407653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1954076040448561703700007792129718001379123708343993324894977753865009526333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7936239832187462747449 : Int) * (198461411735384807973038840288580571773718100901695 : Int) * (1954076040448561703700007792129718001379123708343993324894977753865009526333 : Int) = (1575037360966517278389824473455200650170002509120531509640294348961026055 : Int) * 1412763312569766267061561 * 1383158822898767677245368736945861725571249083407653 := rfl
  have hBridge23 : ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH3) = N3.frac (1575037360966517278389824473455200650170002509120531509640294348961026055) (1954076040448561703700007792129718001379123708343993324894977753865009526333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1954076040448561703700007792129718001379123708343993324894977753865009526333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9770380202242808518500038960648590006895618541719966624474888769325047631665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1954076040448561703700007792129718001379123708343993324894977753865009526333 + (1575037360966517278389824473455200650170002509120531509640294348961026055 : Int) * 5) * (9770380202242808518500038960648590006895618541719966624474888769325047631665 : Int) = (1961951227253394290091956914496994004629973720889595982443179225609814656608 : Int) * 5 * 1954076040448561703700007792129718001379123708343993324894977753865009526333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH3)) = N3.frac (1961951227253394290091956914496994004629973720889595982443179225609814656608) (9770380202242808518500038960648590006895618541719966624474888769325047631665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9770380202242808518500038960648590006895618541719966624474888769325047631665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9770380202242808518500038960648590006895618541719966624474888769325047631665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1961951227253394290091956914496994004629973720889595982443179225609814656608 : Int) * 9770380202242808518500038960648590006895618541719966624474888769325047631665 = (1961951227253394290091956914496994004629973720889595982443179225609814656608 : Int) * 9770380202242808518500038960648590006895618541719966624474888769325047631665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH3)) = q11EdgeS000G023082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 2 3 q11EdgeS000G023082P00LogH3 q11EdgeS000G023082P00LogH2 q11EdgeS000G023082P00LogH3_exact hBridge32
theorem q11EdgeS000G023082P00LogH1_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 1 5 = q11EdgeS000G023082P00LogH1 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH1 = N3.frac (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347) (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P00LogH2 = N3.frac (1961951227253394290091956914496994004629973720889595982443179225609814656608) (9770380202242808518500038960648590006895618541719966624474888769325047631665) := rfl
  have hInt19 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9770380202242808518500038960648590006895618541719966624474888769325047631665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7936239832187462747449 : Int) * (1961951227253394290091956914496994004629973720889595982443179225609814656608 : Int) * (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) = (15570515478537464489651010067390389225858129138796878010587364794267916313072947687843404162992992 : Int) * 1412763312569766267061561 * 9770380202242808518500038960648590006895618541719966624474888769325047631665 := rfl
  have hBridge23 : ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH2) = N3.frac (15570515478537464489651010067390389225858129138796878010587364794267916313072947687843404162992992) (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 + (15570515478537464489651010067390389225858129138796878010587364794267916313072947687843404162992992 : Int) * 3) * (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) = (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347 : Int) * 3 * 13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH2)) = N3.frac (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347) (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347 : Int) * 13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 = (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347 : Int) * 13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH2)) = q11EdgeS000G023082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 1 4 q11EdgeS000G023082P00LogH2 q11EdgeS000G023082P00LogH1 q11EdgeS000G023082P00LogH2_exact hBridge32
theorem q11EdgeS000G023082P00LogH0_exact : hsum (q11EdgeS000G023082P00LogY ^ 2) 0 6 = q11EdgeS000G023082P00LogH0 := by
  have hBridge1 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt2 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge6 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge8 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P00LogH0 = N3.frac (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268) (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P00LogH1 = N3.frac (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347) (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065) := rfl
  have hInt19 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7936239832187462747449 : Int) * (4616648748674075146616981919062982675706739734068069847846878843001511040105291814587635838098969347 : Int) * (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) = (36638831690445602022776361976515350155897669908428778144195355309968477657639859958150597822838232601003958246963853445803 : Int) * 1412763312569766267061561 * 13803234699586613046381992726986776859442644814787818909508874434621729371376656600699377301807929065 := rfl
  have hBridge23 : ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH1) = N3.frac (36638831690445602022776361976515350155897669908428778144195355309968477657639859958150597822838232601003958246963853445803) (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 + (36638831690445602022776361976515350155897669908428778144195355309968477657639859958150597822838232601003958246963853445803 : Int) * 1) * (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) = (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268 : Int) * 1 * 19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH1)) = N3.frac (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268) (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268 : Int) * 19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 = (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268 : Int) * 19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P00LogY ^ 2) * q11EdgeS000G023082P00LogH1)) = q11EdgeS000G023082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 0 5 q11EdgeS000G023082P00LogH1 q11EdgeS000G023082P00LogH0 q11EdgeS000G023082P00LogH1_exact hBridge32
theorem q11EdgeS000G023082P00LogP0_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P00LogP0 := by
  have hBridge1 : q11EdgeS000G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P00LogP1_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P00LogP1 := by
  have hBridge1 : q11EdgeS000G023082P00LogP1 = N3.frac (7936239832187462747449) (1412763312569766267061561) := rfl
  have hBridge2 : q11EdgeS000G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt4 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge8 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge10 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7936239832187462747449 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1 * 1412763312569766267061561 := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogP0 * (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7936239832187462747449 : Int) * 1412763312569766267061561 = (7936239832187462747449 : Int) * 1412763312569766267061561 := rfl
  have hBridge19 : (q11EdgeS000G023082P00LogP0 * (q11EdgeS000G023082P00LogY ^ 2)) = q11EdgeS000G023082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 0 q11EdgeS000G023082P00LogP0 q11EdgeS000G023082P00LogP1 q11EdgeS000G023082P00LogP0_exact hBridge19
theorem q11EdgeS000G023082P00LogP2_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P00LogP2 := by
  have hBridge1 : q11EdgeS000G023082P00LogP2 = N3.frac (62983902673998886870676962658817127556007601) (1995900177343099101364168451581330051329363756721) := rfl
  have hBridge2 : q11EdgeS000G023082P00LogP1 = N3.frac (7936239832187462747449) (1412763312569766267061561) := rfl
  have hBridge3 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt4 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge8 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge10 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge9.trans hBridge8
  have hInt11 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1995900177343099101364168451581330051329363756721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7936239832187462747449 : Int) * (7936239832187462747449 : Int) * (1995900177343099101364168451581330051329363756721 : Int) = (62983902673998886870676962658817127556007601 : Int) * 1412763312569766267061561 * 1412763312569766267061561 := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogP1 * (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (62983902673998886870676962658817127556007601) (1995900177343099101364168451581330051329363756721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1995900177343099101364168451581330051329363756721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1995900177343099101364168451581330051329363756721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62983902673998886870676962658817127556007601 : Int) * 1995900177343099101364168451581330051329363756721 = (62983902673998886870676962658817127556007601 : Int) * 1995900177343099101364168451581330051329363756721 := rfl
  have hBridge19 : (q11EdgeS000G023082P00LogP1 * (q11EdgeS000G023082P00LogY ^ 2)) = q11EdgeS000G023082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 1 q11EdgeS000G023082P00LogP1 q11EdgeS000G023082P00LogP2 q11EdgeS000G023082P00LogP1_exact hBridge19
theorem q11EdgeS000G023082P00LogP3_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P00LogP3 := by
  have hBridge1 : q11EdgeS000G023082P00LogP3 = N3.frac (499855357188008412147056592966025951088384572687070503508987359849) (2819734546101820640259751503794686870676946188086570454393907292734501481) := rfl
  have hBridge2 : q11EdgeS000G023082P00LogP2 = N3.frac (62983902673998886870676962658817127556007601) (1995900177343099101364168451581330051329363756721) := rfl
  have hBridge3 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt4 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge8 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge10 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge9.trans hBridge8
  have hInt11 : (1995900177343099101364168451581330051329363756721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2819734546101820640259751503794686870676946188086570454393907292734501481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62983902673998886870676962658817127556007601 : Int) * (7936239832187462747449 : Int) * (2819734546101820640259751503794686870676946188086570454393907292734501481 : Int) = (499855357188008412147056592966025951088384572687070503508987359849 : Int) * 1995900177343099101364168451581330051329363756721 * 1412763312569766267061561 := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogP2 * (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (499855357188008412147056592966025951088384572687070503508987359849) (2819734546101820640259751503794686870676946188086570454393907292734501481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2819734546101820640259751503794686870676946188086570454393907292734501481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2819734546101820640259751503794686870676946188086570454393907292734501481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (499855357188008412147056592966025951088384572687070503508987359849 : Int) * 2819734546101820640259751503794686870676946188086570454393907292734501481 = (499855357188008412147056592966025951088384572687070503508987359849 : Int) * 2819734546101820640259751503794686870676946188086570454393907292734501481 := rfl
  have hBridge19 : (q11EdgeS000G023082P00LogP2 * (q11EdgeS000G023082P00LogY ^ 2)) = q11EdgeS000G023082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 2 q11EdgeS000G023082P00LogP2 q11EdgeS000G023082P00LogP3 q11EdgeS000G023082P00LogP2_exact hBridge19
theorem q11EdgeS000G023082P00LogP4_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P00LogP4 := by
  have hBridge1 : q11EdgeS000G023082P00LogP4 = N3.frac (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201) (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841) := rfl
  have hBridge2 : q11EdgeS000G023082P00LogP3 = N3.frac (499855357188008412147056592966025951088384572687070503508987359849) (2819734546101820640259751503794686870676946188086570454393907292734501481) := rfl
  have hBridge3 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt4 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge8 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge10 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge9.trans hBridge8
  have hInt11 : (2819734546101820640259751503794686870676946188086570454393907292734501481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499855357188008412147056592966025951088384572687070503508987359849 : Int) * (7936239832187462747449 : Int) * (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 : Int) = (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201 : Int) * 2819734546101820640259751503794686870676946188086570454393907292734501481 * 1412763312569766267061561 := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogP3 * (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201) (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201 : Int) * 3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 = (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201 : Int) * 3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 := rfl
  have hBridge19 : (q11EdgeS000G023082P00LogP3 * (q11EdgeS000G023082P00LogY ^ 2)) = q11EdgeS000G023082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 3 q11EdgeS000G023082P00LogP3 q11EdgeS000G023082P00LogP4 q11EdgeS000G023082P00LogP3_exact hBridge19
theorem q11EdgeS000G023082P00LogP5_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P00LogP5 := by
  have hBridge1 : q11EdgeS000G023082P00LogP5 = N3.frac (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249) (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801) := rfl
  have hBridge2 : q11EdgeS000G023082P00LogP4 = N3.frac (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201) (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841) := rfl
  have hBridge3 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt4 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge8 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge10 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge9.trans hBridge8
  have hInt11 : (3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3966971996047764131818108482432797349709221910999490065167345336325113871109106369775201 : Int) * (7936239832187462747449 : Int) * (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 : Int) = (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249 : Int) * 3983617517918214443400286501294885096520243813791578328862590024421855518434821529783370072671841 * 1412763312569766267061561 := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogP4 * (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249) (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249 : Int) * 5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 = (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249 : Int) * 5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 := rfl
  have hBridge19 : (q11EdgeS000G023082P00LogP4 * (q11EdgeS000G023082P00LogY ^ 2)) = q11EdgeS000G023082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 4 q11EdgeS000G023082P00LogP4 q11EdgeS000G023082P00LogP5 q11EdgeS000G023082P00LogP4_exact hBridge19
theorem q11EdgeS000G023082P00LogP6_exact : (q11EdgeS000G023082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P00LogP6 := by
  have hBridge1 : q11EdgeS000G023082P00LogP6 = N3.frac (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801) (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361) := rfl
  have hBridge2 : q11EdgeS000G023082P00LogP5 = N3.frac (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249) (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801) := rfl
  have hBridge3 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hInt4 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge8 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge10 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge9.trans hBridge8
  have hInt11 : (5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31482841168206471746908128550764377405593544690484448387557356365097055816537086777110764206927477711966212249 : Int) * (7936239832187462747449 : Int) * (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 : Int) = (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801 : Int) * 5627908680625086864769727432060481383542821710364189906732091305695341115078844876991052339795816913478139607631298203801 * 1412763312569766267061561 := rfl
  have hBridge15 : (q11EdgeS000G023082P00LogP5 * (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801) (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801 : Int) * 7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 = (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801 : Int) * 7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 := rfl
  have hBridge19 : (q11EdgeS000G023082P00LogP5 * (q11EdgeS000G023082P00LogY ^ 2)) = q11EdgeS000G023082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00LogY ^ 2) 5 q11EdgeS000G023082P00LogP5 q11EdgeS000G023082P00LogP6 q11EdgeS000G023082P00LogP5_exact hBridge19
def q11EdgeS000G023082P00LogPositive : QI := ⟨((422343406865 : Rat) / 274877906944), ((844686813731 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082P00LogPositive_exact : logPos q11EdgeS000G023082P00LogArgument q11EdgeS000G023082P00LogK = q11EdgeS000G023082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P00LogArgument q11EdgeS000G023082P00LogK q11EdgeS000G023082P00LogDown q11EdgeS000G023082P00LogUp q11EdgeS000G023082P00LogY q11EdgeS000G023082P00LogH0 q11EdgeS000G023082P00LogP6 q11EdgeS000G023082P00LogPositive
    q11EdgeS000G023082P00LogDown_exact q11EdgeS000G023082P00LogUp_exact q11EdgeS000G023082P00LogY_exact q11EdgeS000G023082P00LogH0_exact q11EdgeS000G023082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00LogDown = N3.frac (638841389781) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082P00LogUp = N3.frac (1277682779563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P00LogY = N3.frac (89085575893) (1188597203669) := rfl
  have hBridge7 : q11EdgeS000G023082P00LogH0 = N3.frac (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268) (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465) := rfl
  have hBridge8 : q11EdgeS000G023082P00LogP6 = N3.frac (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801) (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638841389781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638841389780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188597203669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188597203668 rfl
  have hInt15 : (0 : Int) * 1188597203669 ≤ (89085575893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89085575893 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G023082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89085575893 : Int) * (19537342410056371588449881914066083344131774896320346804970891729544325441405837358732146955215343837802757698689412129616268 : Int) * (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) = (1740495400018604417551060917482422171970914468718938461734314444828207034417850448634547343837665385620667453331285650908484795881427324 : Int) * 1188597203669 * 19500703578365925986427105552089567993975877226411918026826696374234356963748197498773996357392505605201753740442448276170465 := rfl
  have hBridge21 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0) = N3.frac (1740495400018604417551060917482422171970914468718938461734314444828207034417850448634547343837665385620667453331285650908484795881427324) (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1740495400018604417551060917482422171970914468718938461734314444828207034417850448634547343837665385620667453331285650908484795881427324 : Int) * (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) = (3480990800037208835102121834964844343941828937437876923468628889656414068835700897269094687675330771241334906662571301816969591762854648 : Int) * 1 * 23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) = N3.frac (3480990800037208835102121834964844343941828937437876923468628889656414068835700897269094687675330771241334906662571301816969591762854648) (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9450420966040289536703032740563084983218659265579576528666244770191903521733743682814437173674317840925698026460250851046438260147920848719199861813277641509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89085575893 : Int) * (249855378109551472980887382590530678362069477832185295178137845790840728887401194398655901151217451497421111219257000580055417302801 : Int) * (9450420966040289536703032740563084983218659265579576528666244770191903521733743682814437173674317840925698026460250851046438260147920848719199861813277641509 : Int) = (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * 1188597203669 * 7950902910480040469682886900033563049782984879928881713844839750670106303906086648852113448555922559950518269773645200617108991240891329591193361 := rfl
  have hBridge31 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) = N3.frac (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293) (9450420966040289536703032740563084983218659265579576528666244770191903521733743682814437173674317840925698026460250851046438260147920848719199861813277641509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188597203669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89085575893 : Int) * (89085575893 : Int) * (1412763312569766267061561 : Int) = (7936239832187462747449 : Int) * 1188597203669 * 1188597203669 := rfl
  have hBridge36 : (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) = N3.frac (7936239832187462747449) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G023082P00LogY ^ 2) = (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogY) := pow_two q11EdgeS000G023082P00LogY
  have hBridge38 : (q11EdgeS000G023082P00LogY ^ 2) = N3.frac (7936239832187462747449) (1412763312569766267061561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1412763312569766267061561 - (7936239832187462747449 : Int) * 1) * (1412763312569766267061561 : Int) = (1404827072737578804314112 : Int) * 1 * 1412763312569766267061561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2)) = N3.frac (1404827072737578804314112) (1412763312569766267061561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9450420966040289536703032740563084983218659265579576528666244770191903521733743682814437173674317840925698026460250851046438260147920848719199861813277641509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1412763312569766267061561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9397332945821810998019641600253012964049360273820709510024309348131791422964594438703464934510097258464778608715436050433084244837086501521168983461176803328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404827072737578804314112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * 1412763312569766267061561 * (9397332945821810998019641600253012964049360273820709510024309348131791422964594438703464934510097258464778608715436050433084244837086501521168983461176803328 : Int) = (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * 9450420966040289536703032740563084983218659265579576528666244770191903521733743682814437173674317840925698026460250851046438260147920848719199861813277641509 * (1404827072737578804314112 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))) = N3.frac (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293) (9397332945821810998019641600253012964049360273820709510024309348131791422964594438703464934510097258464778608715436050433084244837086501521168983461176803328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9397332945821810998019641600253012964049360273820709510024309348131791422964594438703464934510097258464778608715436050433084244837086501521168983461176803328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * (4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 : Int) = (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * 1 * 9397332945821810998019641600253012964049360273820709510024309348131791422964594438703464934510097258464778608715436050433084244837086501521168983461176803328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2)))) = N3.frac (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293) (4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G023082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G023082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G023082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G023082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277682779563 : Int) * 549755813888 - (638841389781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G023082P00LogUp - q11EdgeS000G023082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277682779562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638841389781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277682779562 : Int) = (1 : Int) * 1099511627776 * (638841389781 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G023082P00LogUp - q11EdgeS000G023082P00LogDown) / q11EdgeS000G023082P00LogDown) = N3.frac (1) (1277682779562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (110754281147185629619517204574410509933438888941458362082429360174410398913511291599005122442440431974763462174146210594389921457008519482213777305078155182080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3480990800037208835102121834964844343941828937437876923468628889656414068835700897269094687675330771241334906662571301816969591762854648 : Int) * 4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 - (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * 23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085) * (110754281147185629619517204574410509933438888941458362082429360174410398913511291599005122442440431974763462174146210594389921457008519482213777305078155182080 : Int) = (16633299713750205304465607890309100318654836345192127835153796443912868321018978717562049573273971761257824332338773205588818097696040555735742480513725324769 : Int) * 23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 * 4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) = N3.frac (16633299713750205304465607890309100318654836345192127835153796443912868321018978717562049573273971761257824332338773205588818097696040555735742480513725324769) (110754281147185629619517204574410509933438888941458362082429360174410398913511291599005122442440431974763462174146210594389921457008519482213777305078155182080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G023082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (110754281147185629619517204574410509933438888941458362082429360174410398913511291599005122442440431974763462174146210594389921457008519482213777305078155182080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10562351336210787736846657235566187852233780759950481613390861527863540545798424873257171863788645932651849954046841678084365983677722881528260927684608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16633299713750205304465607890309100318654836345192127835153796443912868321018978717562049573273971761257824332338773205588818097696040555735742480513725324769 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 110754281147185629619517204574410509933438888941458362082429360174410398913511291599005122442440431974763462174146210594389921457008519482213777305078155182080) * (10562351336210787736846657235566187852233780759950481613390861527863540545798424873257171863788645932651849954046841678084365983677722881528260927684608000000000000000000000 : Int) = (16228803170965257069729594107327807689595366006804905591128795419983146452329725825110930826091293258155501478942025861066891165975317925935816581934557298217384060515847697 : Int) * 110754281147185629619517204574410509933438888941458362082429360174410398913511291599005122442440431974763462174146210594389921457008519482213777305078155182080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogK : Rat) * L2.lo)) = N3.frac (16228803170965257069729594107327807689595366006804905591128795419983146452329725825110930826091293258155501478942025861066891165975317925935816581934557298217384060515847697) (10562351336210787736846657235566187852233780759950481613390861527863540545798424873257171863788645932651849954046841678084365983677722881528260927684608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3480990800037208835102121834964844343941828937437876923468628889656414068835700897269094687675330771241334906662571301816969591762854648 : Int) * 4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 + (22258510248852658614428781860254847690368913399958024231630606015615472357574016555140306779199088344719554897303513288246071900274463846976293 : Int) * 23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085) * (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 : Int) = (116433097996258782439641376609506463728597738516082716587498561255386516347118004128812346438380998630041906025525169892237836843257405093877287936665579450073 : Int) * 23178481742823801631899078107519164937465969508754465357021063436092257827977464752081912126208724098600212996464655255884384146967436085 * 4698666472910905499009820800126506482024680136910354755012154674065895711482297219351732467255048629232389304357718025216542122418543250760584491730588401664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) = N3.frac (116433097996258782439641376609506463728597738516082716587498561255386516347118004128812346438380998630041906025525169892237836843257405093877287936665579450073) (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277682779562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((116433097996258782439641376609506463728597738516082716587498561255386516347118004128812346438380998630041906025525169892237836843257405093877287936665579450073 : Int) * 1277682779562 + (1 : Int) * 775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560) * (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 : Int) = (116433097996865568396556340789007556122315647149071036429955147095553345643521250656263550735128790236869866677553360333066483596439503022827084481043760180953 : Int) * 775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 * 1277682779562 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogUp - q11EdgeS000G023082P00LogDown) / q11EdgeS000G023082P00LogDown)) = N3.frac (116433097996865568396556340789007556122315647149071036429955147095553345643521250656263550735128790236869866677553360333066483596439503022827084481043760180953) (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G023082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (73936459353475514157926600648963314965636465319653371293736030695044783820588974112800203046520521528562949678327891746590561885744060170697826493792256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((116433097996865568396556340789007556122315647149071036429955147095553345643521250656263550735128790236869866677553360333066483596439503022827084481043760180953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560) * (73936459353475514157926600648963314965636465319653371293736030695044783820588974112800203046520521528562949678327891746590561885744060170697826493792256000000000000000000000 : Int) = (113601622196815367609716622013175953104130322362267507236632295749153235308972266364209872001644651446619757307071120604722671353413268465654714831652500813275567291930549641 : Int) * 775279968030299407336620432020873569534072222590208534577005521220872792394579041193035857097083023823344235219023474160729450199059636375496441135547086274560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogUp - q11EdgeS000G023082P00LogDown) / q11EdgeS000G023082P00LogDown)) + ((q11EdgeS000G023082P00LogK : Rat) * L2.hi)) = N3.frac (113601622196815367609716622013175953104130322362267507236632295749153235308972266364209872001644651446619757307071120604722671353413268465654714831652500813275567291930549641) (73936459353475514157926600648963314965636465319653371293736030695044783820588974112800203046520521528562949678327891746590561885744060170697826493792256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10562351336210787736846657235566187852233780759950481613390861527863540545798424873257171863788645932651849954046841678084365983677722881528260927684608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689373627460 : Int) * 10562351336210787736846657235566187852233780759950481613390861527863540545798424873257171863788645932651849954046841678084365983677722881528260927684608000000000000000000000 ≤ (16228803170965257069729594107327807689595366006804905591128795419983146452329725825110930826091293258155501478942025861066891165975317925935816581934557298217384060515847697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2923691699956717284068983564521950540658226175872307350375558552983139350745071376900423849899404293375008375046584161490543424759906194706614300800931478336191572970831872 rfl
  have hInt114 : (16228803170965257069729594107327807689595366006804905591128795419983146452329725825110930826091293258155501478942025861066891165975317925935816581934557298217384060515847697 : Int) * 1099511627776 < ((1689373627460 : Int)+1) * 10562351336210787736846657235566187852233780759950481613390861527863540545798424873257171863788645932651849954046841678084365983677722881528260927684608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7638659636254070452777673671044237311575554584078174263015302974880401195053353496356748013889241639276841579000257516593822558917816686821646626883676521663808427029168127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogK : Rat) * L2.lo))) = N3.frac (1689373627460) 1099511627776 := root129_rdn_cert (1689373627460 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (73936459353475514157926600648963314965636465319653371293736030695044783820588974112800203046520521528562949678327891746590561885744060170697826493792256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689373627462 : Int)-1) * 73936459353475514157926600648963314965636465319653371293736030695044783820588974112800203046520521528562949678327891746590561885744060170697826493792256000000000000000000000 < (113601622196815367609716622013175953104130322362267507236632295749153235308972266364209872001644651446619757307071120604722671353413268465654714831652500813275567291930549641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10925713272825178867334224409826789695419686466710393239871607389897073310346419579201272111107709057044514188817340776856230702467450593116460315040807600382825318282428415 rfl
  have hInt118 : (113601622196815367609716622013175953104130322362267507236632295749153235308972266364209872001644651446619757307071120604722671353413268465654714831652500813275567291930549641 : Int) * 1099511627776 ≤ (1689373627462 : Int) * 73936459353475514157926600648963314965636465319653371293736030695044783820588974112800203046520521528562949678327891746590561885744060170697826493792256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63010746080650335290592376239136525270216778852942978053864423305147710510242554533598930935412812471518435489510550969734331183276609577581366178751448399617174681717571584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogUp - q11EdgeS000G023082P00LogDown) / q11EdgeS000G023082P00LogDown)) + ((q11EdgeS000G023082P00LogK : Rat) * L2.hi))) = N3.frac (1689373627462) 1099511627776 := root129_rup_cert (1689373627462 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G023082P00LogPositive.lo = N3.frac (422343406865) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G023082P00LogPositive.hi = N3.frac (844686813731) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689373627460 : Int) * 274877906944 = (422343406865 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogK : Rat) * L2.lo))) = q11EdgeS000G023082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689373627462 : Int) * 549755813888 = (844686813731 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P00LogY * q11EdgeS000G023082P00LogP6) / ((1 : Rat) - (q11EdgeS000G023082P00LogY ^ 2))))) + ((q11EdgeS000G023082P00LogUp - q11EdgeS000G023082P00LogDown) / q11EdgeS000G023082P00LogDown)) + ((q11EdgeS000G023082P00LogK : Rat) * L2.hi))) = q11EdgeS000G023082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G023082P00LogValue : QI := ⟨((422343406865 : Rat) / 274877906944), ((844686813731 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082P00LogValue_exact : logI q11EdgeS000G023082P00LogArgument = q11EdgeS000G023082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P00LogArgument q11EdgeS000G023082P00LogK q11EdgeS000G023082P00LogPositive q11EdgeS000G023082P00LogValue q11EdgeS000G023082P00LogK_exact q11EdgeS000G023082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00LogArgument = N3.frac (7267506517129406214305233051512459461135361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (7267506517129406214305233051512459461135361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7267506517129406214305233051512459461135360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P00LogPositive.lo = N3.frac (422343406865) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G023082P00LogPositive.hi = N3.frac (844686813731) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G023082P00LogValue.lo = N3.frac (422343406865) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G023082P00LogValue.hi = N3.frac (844686813731) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422343406865 : Int) * 274877906944 = (422343406865 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G023082P00LogPositive.lo = q11EdgeS000G023082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844686813731 : Int) * 549755813888 = (844686813731 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G023082P00LogPositive.hi = q11EdgeS000G023082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P00AtanMagnitude : Rat := ((299481938483543612359 : Rat) / 5733341325000000000)
def q11EdgeS000G023082P00AtanReduced : Rat := ((5733341325000000000 : Rat) / 299481938483543612359)
def q11EdgeS000G023082P00AtanRatio : Rat := ((5733341325000000000 : Rat) / 299481938483543612359)
def q11EdgeS000G023082P00AtanDown : Rat := ((21049267561 : Rat) / 1099511627776)
def q11EdgeS000G023082P00AtanUp : Rat := ((10524633781 : Rat) / 549755813888)
def q11EdgeS000G023082P00AtanIndex : Nat := 0
theorem q11EdgeS000G023082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P00AtanArgument = q11EdgeS000G023082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P00AtanArgument = N3.frac (299481938483543612359) (5733341325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5733341325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5733341324999999999 rfl
  have hInt5 : (0 : Int) * 5733341325000000000 ≤ (299481938483543612359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299481938483543612359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P00AtanMagnitude = N3.frac (299481938483543612359) (5733341325000000000) := rfl
  have hInt8 : (5733341325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5733341325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (299481938483543612359 : Int) * 5733341325000000000 = (299481938483543612359 : Int) * 5733341325000000000 := rfl
  have hBridge11 : q11EdgeS000G023082P00AtanArgument = q11EdgeS000G023082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P00AtanMagnitude = q11EdgeS000G023082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P00AtanMagnitude = N3.frac (299481938483543612359) (5733341325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5733341325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5733341324999999999 rfl
  have hInt5 : (1 : Int) * 5733341325000000000 < (299481938483543612359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293748597158543612358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5733341325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5733341325000000000 * (299481938483543612359 : Int) = (5733341325000000000 : Int) * 1 * (299481938483543612359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P00AtanMagnitude) = N3.frac (5733341325000000000) (299481938483543612359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P00AtanReduced = N3.frac (5733341325000000000) (299481938483543612359) := rfl
  have hInt14 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5733341325000000000 : Int) * 299481938483543612359 = (5733341325000000000 : Int) * 299481938483543612359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P00AtanMagnitude) = q11EdgeS000G023082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P00AtanIndex_exact : atIdx q11EdgeS000G023082P00AtanReduced = q11EdgeS000G023082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P00AtanReduced = N3.frac (5733341325000000000) (299481938483543612359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (299481938483543612359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299481938483543612358 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5733341325000000000 : Int) * 8 < (1 : Int) * 299481938483543612359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253615207883543612358 rfl
  have hBridge13 : q11EdgeS000G023082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P00AtanIndex]
theorem q11EdgeS000G023082P00AtanRatio_exact : (q11EdgeS000G023082P00AtanReduced - (q11EdgeS000G023082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P00AtanReduced * ((q11EdgeS000G023082P00AtanIndex : Rat) / 4)) = q11EdgeS000G023082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P00AtanReduced = N3.frac (5733341325000000000) (299481938483543612359) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5733341325000000000 : Int) * 1 - (0 : Int) * 299481938483543612359) * (299481938483543612359 : Int) = (5733341325000000000 : Int) * 299481938483543612359 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P00AtanReduced - ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5733341325000000000) (299481938483543612359) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5733341325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 299481938483543612359 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P00AtanReduced * ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P00AtanReduced * ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5733341325000000000 : Int) * 1 * (299481938483543612359 : Int) = (5733341325000000000 : Int) * 299481938483543612359 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P00AtanReduced - ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P00AtanReduced * ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5733341325000000000) (299481938483543612359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P00AtanRatio = N3.frac (5733341325000000000) (299481938483543612359) := rfl
  have hInt35 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (299481938483543612359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5733341325000000000 : Int) * 299481938483543612359 = (5733341325000000000 : Int) * 299481938483543612359 := rfl
  have hBridge38 : ((q11EdgeS000G023082P00AtanReduced - ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P00AtanReduced * ((q11EdgeS000G023082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P00AtanDown_exact : rdn q11EdgeS000G023082P00AtanRatio = q11EdgeS000G023082P00AtanDown := by
  have hBridge1 : q11EdgeS000G023082P00AtanRatio = N3.frac (5733341325000000000) (299481938483543612359) := rfl
  have hInt2 : 0 < (299481938483543612359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21049267561 : Int) * 299481938483543612359 ≤ (5733341325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19106551242942613601 rfl
  have hInt4 : (5733341325000000000 : Int) * 1099511627776 < ((21049267561 : Int)+1) * 299481938483543612359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280375387240600998757 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P00AtanRatio) = N3.frac (21049267561) 1099511627776 := root129_rdn_cert (21049267561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21049267561 : Int) * 1099511627776 = (21049267561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P00AtanRatio) = q11EdgeS000G023082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P00AtanUp_exact : rup q11EdgeS000G023082P00AtanRatio = q11EdgeS000G023082P00AtanUp := by
  have hBridge1 : q11EdgeS000G023082P00AtanRatio = N3.frac (5733341325000000000) (299481938483543612359) := rfl
  have hInt2 : 0 < (299481938483543612359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21049267562 : Int)-1) * 299481938483543612359 < (5733341325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19106551242942613600 rfl
  have hInt4 : (5733341325000000000 : Int) * 1099511627776 ≤ (21049267562 : Int) * 299481938483543612359 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280375387240600998758 rfl
  have hBridge5 : (rup q11EdgeS000G023082P00AtanRatio) = N3.frac (21049267562) 1099511627776 := root129_rup_cert (21049267562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P00AtanUp = N3.frac (10524633781) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21049267562 : Int) * 549755813888 = (10524633781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P00AtanRatio) = q11EdgeS000G023082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P00AtanH0 : Rat := ((1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G023082P00AtanH1 : Rat := ((352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G023082P00AtanH2 : Rat := ((174872081429001581214694396413626114848943070119910424973166570168049696099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G023082P00AtanH3 : Rat := ((144647430123727062244623561006979769370635048803615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G023082P00AtanH4 : Rat := ((13294196370777229819769447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P00AtanP1 : Rat := ((443071664854566888721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082P00AtanP2 : Rat := ((196312500196997643500117170786289997015841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082P00AtanP3 : Rat := ((86980506294046236220064674846517556602152542181695617921229361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082P00AtanP4 : Rat := ((38538597733596199818041575724566367065916929393478578157519651587111248685204937281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082P00AtanP5 : Rat := ((17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082P00AtanP6 : Rat := ((7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082P00AtanH6_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 6 0 = q11EdgeS000G023082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P00AtanH5_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 5 1 = q11EdgeS000G023082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-443071664854566888721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH6)) = q11EdgeS000G023082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P00AtanDown ^ 2) 5 0 q11EdgeS000G023082P00AtanH6 q11EdgeS000G023082P00AtanH5 q11EdgeS000G023082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14bb0dce65a90bec : q11EdgeS000G023082P00AtanH4 = N3.frac (13294196370777229819769447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanH4_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 4 2 = q11EdgeS000G023082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH4 = N3.frac (13294196370777229819769447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14bb0dce65a90bec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-443071664854566888721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-443071664854566888721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH5) = N3.frac (-443071664854566888721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-443071664854566888721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294196370777229819769447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH5)) = N3.frac (13294196370777229819769447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294196370777229819769447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294196370777229819769447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH5)) = q11EdgeS000G023082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P00AtanDown ^ 2) 4 1 q11EdgeS000G023082P00AtanH5 q11EdgeS000G023082P00AtanH4 q11EdgeS000G023082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e0c2dade1bbd423 : q11EdgeS000G023082P00AtanH3 = N3.frac (144647430123727062244623561006979769370635048803615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanH3_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 3 3 = q11EdgeS000G023082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH3 = N3.frac (144647430123727062244623561006979769370635048803615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e0c2dade1bbd423
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P00AtanH4 = N3.frac (13294196370777229819769447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14bb0dce65a90bec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-443071664854566888721 : Int) * (13294196370777229819769447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5890281718903808220176775990321367900324707287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH4) = N3.frac (-5890281718903808220176775990321367900324707287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5890281718903808220176775990321367900324707287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144647430123727062244623561006979769370635048803615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH4)) = N3.frac (144647430123727062244623561006979769370635048803615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144647430123727062244623561006979769370635048803615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144647430123727062244623561006979769370635048803615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH4)) = q11EdgeS000G023082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P00AtanDown ^ 2) 3 2 q11EdgeS000G023082P00AtanH4 q11EdgeS000G023082P00AtanH3 q11EdgeS000G023082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e11f3b1d14713ee : q11EdgeS000G023082P00AtanH2 = N3.frac (174872081429001581214694396413626114848943070119910424973166570168049696099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanH2_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 2 4 = q11EdgeS000G023082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH2 = N3.frac (174872081429001581214694396413626114848943070119910424973166570168049696099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e11f3b1d14713ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P00AtanH3 = N3.frac (144647430123727062244623561006979769370635048803615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e0c2dade1bbd423
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-443071664854566888721 : Int) * (144647430123727062244623561006979769370635048803615 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-9155596811693482810411231984563643595567134155170376174488751983932345 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH3) = N3.frac (-9155596811693482810411231984563643595567134155170376174488751983932345) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-9155596811693482810411231984563643595567134155170376174488751983932345 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174872081429001581214694396413626114848943070119910424973166570168049696099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH3)) = N3.frac (174872081429001581214694396413626114848943070119910424973166570168049696099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174872081429001581214694396413626114848943070119910424973166570168049696099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174872081429001581214694396413626114848943070119910424973166570168049696099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH3)) = q11EdgeS000G023082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P00AtanDown ^ 2) 2 3 q11EdgeS000G023082P00AtanH3 q11EdgeS000G023082P00AtanH2 q11EdgeS000G023082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e59782bd8b9db177 : q11EdgeS000G023082P00AtanH1 = N3.frac (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanH1_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 1 5 = q11EdgeS000G023082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH1 = N3.frac (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e59782bd8b9db177
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P00AtanH2 = N3.frac (174872081429001581214694396413626114848943070119910424973166570168049696099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e11f3b1d14713ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-443071664854566888721 : Int) * (174872081429001581214694396413626114848943070119910424973166570168049696099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-77480864255331118998373032386491745250001804295513689851433659858062394265075201651832000799379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH2) = N3.frac (-77480864255331118998373032386491745250001804295513689851433659858062394265075201651832000799379) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-77480864255331118998373032386491745250001804295513689851433659858062394265075201651832000799379 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH2)) = N3.frac (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH2)) = q11EdgeS000G023082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P00AtanDown ^ 2) 1 4 q11EdgeS000G023082P00AtanH2 q11EdgeS000G023082P00AtanH1 q11EdgeS000G023082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48a35d5f8c4f1213 : q11EdgeS000G023082P00AtanH0 = N3.frac (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanH0_exact : hsum (-q11EdgeS000G023082P00AtanDown ^ 2) 0 6 = q11EdgeS000G023082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge8 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (-443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P00AtanH0 = N3.frac (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48a35d5f8c4f1213
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P00AtanH1 = N3.frac (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e59782bd8b9db177
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-443071664854566888721 : Int) * (352360380062694832476180208485589607164196244384552193351410431630808192359540615552136912343735661 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-156120900223166137448148607245630736375394184979573992553438892036771653829417189883680288141183926040015587915226379581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH1) = N3.frac (-156120900223166137448148607245630736375394184979573992553438892036771653829417189883680288141183926040015587915226379581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-156120900223166137448148607245630736375394184979573992553438892036771653829417189883680288141183926040015587915226379581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH1)) = N3.frac (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P00AtanDown ^ 2)) * q11EdgeS000G023082P00AtanH1)) = q11EdgeS000G023082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P00AtanDown ^ 2) 0 5 q11EdgeS000G023082P00AtanH1 q11EdgeS000G023082P00AtanH0 q11EdgeS000G023082P00AtanH1_exact hBridge33
theorem q11EdgeS000G023082P00AtanP0_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aece9ed99f78da29 : q11EdgeS000G023082P00AtanP1 = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanP1_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP1 = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aece9ed99f78da29
  have hBridge2 : q11EdgeS000G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge10 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (443071664854566888721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00AtanP0 * (q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443071664854566888721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (443071664854566888721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P00AtanP0 * (q11EdgeS000G023082P00AtanDown ^ 2)) = q11EdgeS000G023082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00AtanDown ^ 2) 0 q11EdgeS000G023082P00AtanP0 q11EdgeS000G023082P00AtanP1 q11EdgeS000G023082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1dbf75079779772e : q11EdgeS000G023082P00AtanP2 = N3.frac (196312500196997643500117170786289997015841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanP2_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP2 = N3.frac (196312500196997643500117170786289997015841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dbf75079779772e
  have hBridge2 : q11EdgeS000G023082P00AtanP1 = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aece9ed99f78da29
  have hBridge3 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge10 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443071664854566888721 : Int) * (443071664854566888721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (196312500196997643500117170786289997015841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00AtanP1 * (q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (196312500196997643500117170786289997015841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196312500196997643500117170786289997015841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (196312500196997643500117170786289997015841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P00AtanP1 * (q11EdgeS000G023082P00AtanDown ^ 2)) = q11EdgeS000G023082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00AtanDown ^ 2) 1 q11EdgeS000G023082P00AtanP1 q11EdgeS000G023082P00AtanP2 q11EdgeS000G023082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90748d027e93030b : q11EdgeS000G023082P00AtanP3 = N3.frac (86980506294046236220064674846517556602152542181695617921229361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanP3_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP3 = N3.frac (86980506294046236220064674846517556602152542181695617921229361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90748d027e93030b
  have hBridge2 : q11EdgeS000G023082P00AtanP2 = N3.frac (196312500196997643500117170786289997015841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dbf75079779772e
  have hBridge3 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge10 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196312500196997643500117170786289997015841 : Int) * (443071664854566888721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (86980506294046236220064674846517556602152542181695617921229361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00AtanP2 * (q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (86980506294046236220064674846517556602152542181695617921229361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86980506294046236220064674846517556602152542181695617921229361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (86980506294046236220064674846517556602152542181695617921229361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P00AtanP2 * (q11EdgeS000G023082P00AtanDown ^ 2)) = q11EdgeS000G023082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00AtanDown ^ 2) 2 q11EdgeS000G023082P00AtanP2 q11EdgeS000G023082P00AtanP3 q11EdgeS000G023082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82a826d5819862bd : q11EdgeS000G023082P00AtanP4 = N3.frac (38538597733596199818041575724566367065916929393478578157519651587111248685204937281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanP4_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP4 = N3.frac (38538597733596199818041575724566367065916929393478578157519651587111248685204937281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82a826d5819862bd
  have hBridge2 : q11EdgeS000G023082P00AtanP3 = N3.frac (86980506294046236220064674846517556602152542181695617921229361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90748d027e93030b
  have hBridge3 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge10 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86980506294046236220064674846517556602152542181695617921229361 : Int) * (443071664854566888721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38538597733596199818041575724566367065916929393478578157519651587111248685204937281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00AtanP3 * (q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (38538597733596199818041575724566367065916929393478578157519651587111248685204937281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38538597733596199818041575724566367065916929393478578157519651587111248685204937281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38538597733596199818041575724566367065916929393478578157519651587111248685204937281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P00AtanP3 * (q11EdgeS000G023082P00AtanDown ^ 2)) = q11EdgeS000G023082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00AtanDown ^ 2) 3 q11EdgeS000G023082P00AtanP3 q11EdgeS000G023082P00AtanP4 q11EdgeS000G023082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a61cc8b2c34c9b14 : q11EdgeS000G023082P00AtanP5 = N3.frac (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanP5_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP5 = N3.frac (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a61cc8b2c34c9b14
  have hBridge2 : q11EdgeS000G023082P00AtanP4 = N3.frac (38538597733596199818041575724566367065916929393478578157519651587111248685204937281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82a826d5819862bd
  have hBridge3 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge10 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38538597733596199818041575724566367065916929393478578157519651587111248685204937281 : Int) * (443071664854566888721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00AtanP4 * (q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P00AtanP4 * (q11EdgeS000G023082P00AtanDown ^ 2)) = q11EdgeS000G023082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00AtanDown ^ 2) 4 q11EdgeS000G023082P00AtanP4 q11EdgeS000G023082P00AtanP5 q11EdgeS000G023082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_963488af4b661a1d : q11EdgeS000G023082P00AtanP6 = N3.frac (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanP6_exact : (q11EdgeS000G023082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P00AtanP6 = N3.frac (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_963488af4b661a1d
  have hBridge2 : q11EdgeS000G023082P00AtanP5 = N3.frac (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a61cc8b2c34c9b14
  have hBridge3 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21049267561 : Int) * (21049267561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443071664854566888721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P00AtanDown ^ 2) = (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanDown) := pow_two q11EdgeS000G023082P00AtanDown
  have hBridge10 : (q11EdgeS000G023082P00AtanDown ^ 2) = N3.frac (443071664854566888721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17075360658984906518325664670518441624697613142537736245433108264836019215285153235125190780492111307601 : Int) * (443071664854566888721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P00AtanP5 * (q11EdgeS000G023082P00AtanDown ^ 2)) = N3.frac (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P00AtanP5 * (q11EdgeS000G023082P00AtanDown ^ 2)) = q11EdgeS000G023082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P00AtanDown ^ 2) 5 q11EdgeS000G023082P00AtanP5 q11EdgeS000G023082P00AtanP6 q11EdgeS000G023082P00AtanP5_exact hBridge19
def q11EdgeS000G023082P00AtanSeries : QI := ⟨((422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Rat) / (6435 * 2 ^ 520)), ((422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G023082P00AtanShifted : QI := ⟨((422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Rat) / (6435 * 2 ^ 520)), ((422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G023082P00AtanPositive : QI := ⟨((653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901 : Rat) / (122737884521484375 * 2 ^ 520)), ((653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G023082P00AtanValue : QI := ⟨((426515532393 : Rat) / 274877906944), ((853031064787 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_19b164a0d80145be : q11EdgeS000G023082P00AtanSeries.lo = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b32e77269b28794b : q11EdgeS000G023082P00AtanSeries.hi = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanSeries_exact : atser q11EdgeS000G023082P00AtanRatio = q11EdgeS000G023082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P00AtanRatio q11EdgeS000G023082P00AtanDown q11EdgeS000G023082P00AtanUp q11EdgeS000G023082P00AtanH0 q11EdgeS000G023082P00AtanP6 q11EdgeS000G023082P00AtanSeries
    q11EdgeS000G023082P00AtanDown_exact q11EdgeS000G023082P00AtanUp_exact q11EdgeS000G023082P00AtanH0_exact q11EdgeS000G023082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00AtanDown = N3.frac (21049267561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P00AtanUp = N3.frac (10524633781) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082P00AtanH0 = N3.frac (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48a35d5f8c4f1213
  have hBridge7 : q11EdgeS000G023082P00AtanP6 = N3.frac (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_963488af4b661a1d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21049267561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21049267561 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (21049267561 : Int) * (1278057568752796585742231841534245247056828973265486064858622942595583801244506974151790769585527042634732054538594782841539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (26902175723038768400295515809748080949491740830482132065926153956707587249393072080451554936295859793619529407526125984990246276016379 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanH0) = N3.frac (26902175723038768400295515809748080949491740830482132065926153956707587249393072080451554936295859793619529407526125984990246276016379) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21049267561 : Int) * (7565608475168616914096694576937213501070929185163763596710512441187331095857634908443106814394760554148688139485009568468321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) = N3.frac (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) / (13 : Rat)) = N3.frac (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((26902175723038768400295515809748080949491740830482132065926153956707587249393072080451554936295859793619529407526125984990246276016379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanH0) - ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) / (13 : Rat))) = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((26902175723038768400295515809748080949491740830482132065926153956707587249393072080451554936295859793619529407526125984990246276016379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (159250517055593442015131476775649106881823548457395771548911275835971408760202695952472693282297681180804365225167255155334837681435081 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (422795552860088490153974264664361703220505669593913285640208315849606470261282200505827224440992283740484415689676133319366436535996464444557041207542460302247 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanH0) + ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) / (13 : Rat))) = N3.frac (422795552860088490153974264664361703220505669593913285640208315849606470261282200505827224440992283740484415689676133319366436535996464444557041207542460302247) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10524633781 : Int) * 1099511627776 - (21049267561 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082P00AtanUp - q11EdgeS000G023082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((422795552860088490153974264664361703220505669593913285640208315849606470261282200505827224440992283740484415689676133319366436535996464444557041207542460302247 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanH0) + ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P00AtanUp - q11EdgeS000G023082P00AtanDown)) = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P00AtanSeries.lo = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b164a0d80145be
  have hBridge52 : q11EdgeS000G023082P00AtanSeries.hi = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b32e77269b28794b
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanH0) - ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) / (13 : Rat))) = q11EdgeS000G023082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanH0) + ((q11EdgeS000G023082P00AtanDown * q11EdgeS000G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P00AtanUp - q11EdgeS000G023082P00AtanDown)) = q11EdgeS000G023082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_47b8bfee6c7fe3f9 : q11EdgeS000G023082P00AtanShifted.lo = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1753e47c523a583d : q11EdgeS000G023082P00AtanShifted.hi = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanShifted_exact : atanS q11EdgeS000G023082P00AtanReduced = q11EdgeS000G023082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P00AtanReduced q11EdgeS000G023082P00AtanRatio q11EdgeS000G023082P00AtanIndex q11EdgeS000G023082P00AtanSeries q11EdgeS000G023082P00AtanShifted
    q11EdgeS000G023082P00AtanIndex_exact q11EdgeS000G023082P00AtanRatio_exact q11EdgeS000G023082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00AtanSeries.lo = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b164a0d80145be
  have hBridge5 : q11EdgeS000G023082P00AtanSeries.hi = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b32e77269b28794b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P00AtanSeries.lo) = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P00AtanSeries.hi) = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P00AtanShifted.lo = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47b8bfee6c7fe3f9
  have hBridge17 : q11EdgeS000G023082P00AtanShifted.hi = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1753e47c523a583d
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P00AtanSeries.lo) = q11EdgeS000G023082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P00AtanSeries.hi) = q11EdgeS000G023082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_63c479f0e5cded3d : q11EdgeS000G023082P00AtanPositive.lo = N3.frac (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f8a9723886808f7 : q11EdgeS000G023082P00AtanPositive.hi = N3.frac (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P00AtanPositive_exact : atanP q11EdgeS000G023082P00AtanMagnitude = q11EdgeS000G023082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P00AtanMagnitude q11EdgeS000G023082P00AtanReduced q11EdgeS000G023082P00AtanShifted q11EdgeS000G023082P00AtanPositive
    q11EdgeS000G023082P00AtanReduced_exact q11EdgeS000G023082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00AtanMagnitude = N3.frac (299481938483543612359) (5733341325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5733341325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5733341324999999999 rfl
  have hInt7 : (1 : Int) * 5733341325000000000 < (299481938483543612359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293748597158543612358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P00AtanShifted.lo = N3.frac (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47b8bfee6c7fe3f9
  have hBridge24 : q11EdgeS000G023082P00AtanShifted.hi = N3.frac (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1753e47c523a583d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (422795552880176942075257674673302281394224694771405514688257405205385145296471467645132416206466453513697986524089619621132688154328672168053261323488437584807 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P00AtanShifted.hi) = N3.frac (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (422795552860088490153816606652476665712910689431905393024395310536633648447448778342749612746319683071491467723326658614997440214423548861953259718237839572057 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P00AtanShifted.lo) = N3.frac (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P00AtanPositive.lo = N3.frac (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c479f0e5cded3d
  have hBridge46 : q11EdgeS000G023082P00AtanPositive.hi = N3.frac (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f8a9723886808f7
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P00AtanShifted.hi) = q11EdgeS000G023082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P00AtanShifted.lo) = q11EdgeS000G023082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P00AtanValue_exact : atanI q11EdgeS000G023082P00AtanArgument = q11EdgeS000G023082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P00AtanArgument q11EdgeS000G023082P00AtanMagnitude q11EdgeS000G023082P00AtanPositive q11EdgeS000G023082P00AtanValue
    q11EdgeS000G023082P00AtanMagnitude_exact q11EdgeS000G023082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00AtanArgument = N3.frac (299481938483543612359) (5733341325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5733341325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5733341324999999999 rfl
  have hInt7 : (0 : Int) * 5733341325000000000 ≤ (299481938483543612359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299481938483543612359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P00AtanPositive.lo = N3.frac (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c479f0e5cded3d
  have hBridge10 : q11EdgeS000G023082P00AtanPositive.hi = N3.frac (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f8a9723886808f7
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1706062129572 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162187610367198040814236509391263567129063629375603240497972240371240305445563164790843482778850967463912723476906389317009495441676324189300191757147628388587535535676850176 rfl
  have hInt13 : (653689328472847806913938663473436531486437106976141247397339931415266216914554260600883726361706067821309363472275381703772071514725657085853630117138623846894235425487374901 : Int) * 1099511627776 < ((1706062129572 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 259097760869035417856461004590448443761218201950139197908527358702732114151718450422633378103492897561406392770310591821876765475779125896663189743605062811412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P00AtanPositive.lo) = N3.frac (1706062129572) 1099511627776 := root129_rdn_cert (1706062129572 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1706062129574 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 162187612686545190394481309053407069252958850472098074180914715216753163787562546527585776800892100805453072489854167848938882849990795133250296972643400803696921888300204031 rfl
  have hInt17 : (653689328473230963729121892927060814313262922833927846271368788361444785232399721877930506555474694266712046673491204136468080241788179432536602101757688931734719752424732107 : Int) * 1099511627776 ≤ (1706062129574 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259097758549688268276216204928304941637322980853644364225584883857219255809719068685891084081451764219866043757362813289947378067464654952713084528109290396303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G023082P00AtanPositive.hi) = N3.frac (1706062129574) 1099511627776 := root129_rup_cert (1706062129574 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P00AtanValue.lo = N3.frac (426515532393) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G023082P00AtanValue.hi = N3.frac (853031064787) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706062129572 : Int) * 274877906944 = (426515532393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P00AtanPositive.lo) = q11EdgeS000G023082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706062129574 : Int) * 549755813888 = (853031064787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P00AtanPositive.hi) = q11EdgeS000G023082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P00 : EV := ⟨⟨((-478889135425 : Rat) / 1099511627776), ((-239444567711 : Rat) / 549755813888)⟩, ⟨((422343406865 : Rat) / 549755813888), ((844686813731 : Rat) / 1099511627776)⟩, ⟨((426515532393 : Rat) / 274877906944), ((853031064787 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G023082P00AtU_exact : edge q11EdgeS000G023082P00U q11EdgeS000G023082Y = q11EdgeS000G023082P00 := by
  refine q11Edge082_exact q11EdgeS000G023082P00U q11EdgeS000G023082Y q11EdgeS000G023082P00LogArgument q11EdgeS000G023082P00AtanArgument q11EdgeS000G023082P00LogValue q11EdgeS000G023082P00AtanValue q11EdgeS000G023082P00
    q11EdgeS000G023082P00LogArgument_exact q11EdgeS000G023082P00AtanArgument_exact q11EdgeS000G023082P00LogValue_exact q11EdgeS000G023082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P00U = N3.frac (2695337446351892511231) (1250406181029753845000) := rfl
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
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (2695337446351892511231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695337446351892511231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P00LogValue.lo = N3.frac (422343406865) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G023082P00LogValue.hi = N3.frac (844686813731) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422343406865 : Int) * (549755813888 : Int) = (422343406865 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) = N3.frac (422343406865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844686813731 : Int) * (1099511627776 : Int) = (844686813731 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) = N3.frac (844686813731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P00AtanValue.lo = N3.frac (426515532393) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G023082P00AtanValue.hi = N3.frac (853031064787) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422343406865 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127412407023 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127412407023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695337446351892511231 : Int) * (-127412407023 : Int) * (687418067742598191002272399360000 : Int) = (-343419431778920755127309770775313 : Int) * 1250406181029753845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) - (1 : Rat))) = N3.frac (-343419431778920755127309770775313) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (426515532393 : Int) * (1074090730847809673441050624 : Int) = (68775725464401460520390625 : Int) * 250081236205950769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.lo) = N3.frac (68775725464401460520390625) (1074090730847809673441050624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-343419431778920755127309770775313 : Int) * 1074090730847809673441050624 + (68775725464401460520390625 : Int) * 687418067742598191002272399360000) * (687418067742598191002272399360000 : Int) = (-299402967481703820394259770775313 : Int) * 687418067742598191002272399360000 * 1074090730847809673441050624 := rfl
  have hBridge57 : ((q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.lo)) = N3.frac (-299402967481703820394259770775313) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844686813731 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254824814045 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254824814045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274967227097039276400908959744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695337446351892511231 : Int) * (-254824814045 : Int) * (274967227097039276400908959744000 : Int) = (-137367772711029234561653529807879 : Int) * 1250406181029753845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) - (1 : Rat))) = N3.frac (-137367772711029234561653529807879) (274967227097039276400908959744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (853031064787 : Int) * (2148181461695619346882101248 : Int) = (137551450928964171265546875 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.hi) = N3.frac (137551450928964171265546875) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274967227097039276400908959744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274967227097039276400908959744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-137367772711029234561653529807879 : Int) * 2148181461695619346882101248 + (137551450928964171265546875 : Int) * 274967227097039276400908959744000) * (274967227097039276400908959744000 : Int) = (-119761186992121820639663529807879 : Int) * 274967227097039276400908959744000 * 2148181461695619346882101248 := rfl
  have hBridge77 : ((q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.hi)) = N3.frac (-119761186992121820639663529807879) (274967227097039276400908959744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687418067742598191002272399360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-478889135425 : Int) * 687418067742598191002272399360000 ≤ (-299402967481703820394259770775313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3966072636736888093693142106112 rfl
  have hInt80 : (-299402967481703820394259770775313 : Int) * 1099511627776 < ((-478889135425 : Int)+1) * 687418067742598191002272399360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683451995105861302908579257253887 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.lo))) = N3.frac (-478889135425) 1099511627776 := root129_rdn_cert (-478889135425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274967227097039276400908959744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-478889135422 : Int)-1) * 274967227097039276400908959744000 < (-119761186992121820639663529807879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67056899099657655135535571664895 rfl
  have hInt84 : (-119761186992121820639663529807879 : Int) * 1099511627776 ≤ (-478889135422 : Int) * 274967227097039276400908959744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207910327997381621265373388079104 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.hi))) = N3.frac (-478889135422) 1099511627776 := root129_rup_cert (-478889135422 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P00.g.lo = N3.frac (-478889135425) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-478889135425 : Int) * 1099511627776 = (-478889135425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.lo))) = q11EdgeS000G023082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P00.g.hi = N3.frac (-239444567711) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-478889135422 : Int) * 549755813888 = (-239444567711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P00AtanValue.hi))) = q11EdgeS000G023082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P00.l.lo = N3.frac (422343406865) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422343406865 : Int) * 549755813888 = (422343406865 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.lo) = q11EdgeS000G023082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P00.l.hi = N3.frac (844686813731) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844686813731 : Int) * 1099511627776 = (844686813731 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P00LogValue.hi) = q11EdgeS000G023082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P00.a.lo = N3.frac (426515532393) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426515532393 : Int) * 274877906944 = (426515532393 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G023082P00AtanValue.lo = q11EdgeS000G023082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P00.a.hi = N3.frac (853031064787) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853031064787 : Int) * 549755813888 = (853031064787 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G023082P00AtanValue.hi = q11EdgeS000G023082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P00_exact : edge (q11EdgeS000G023082X - pinnedEdge 0) q11EdgeS000G023082Y = q11EdgeS000G023082P00 := by
  rw [q11EdgeS000G023082P00U_exact]
  exact q11EdgeS000G023082P00AtU_exact

end Li2Lean.P0.Q11Data
end
