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
def q11EdgeS000G005082P00U : Rat := ((168468193612382256519 : Rat) / 78126390273907405000)
def q11EdgeS000G005082P00LogArgument : Rat := ((28382101847722068624587890933302317997361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082P00AtanArgument : Rat := ((168468193612382256519 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082P00U_exact : q11EdgeS000G005082X - pinnedEdge 0 = q11EdgeS000G005082P00U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (8 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (168468193612382256519 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 0) = N3.frac (168468193612382256519) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P00U = N3.frac (168468193612382256519) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168468193612382256519 : Int) * 78126390273907405000 = (168468193612382256519 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 0) = q11EdgeS000G005082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P00LogArgument_exact : q11EdgeS000G005082P00U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P00LogArgument := by
  have hBridge1 : q11EdgeS000G005082P00U = N3.frac (168468193612382256519) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168468193612382256519 : Int) * (168468193612382256519 : Int) * (6103732857230893568861166513834025000000 : Int) = (28381532259019113737048828433302317997361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082P00U * q11EdgeS000G005082P00U) = N3.frac (28381532259019113737048828433302317997361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00U ^ 2) = (q11EdgeS000G005082P00U * q11EdgeS000G005082P00U) := pow_two q11EdgeS000G005082P00U
  have hBridge8 : (q11EdgeS000G005082P00U ^ 2) = N3.frac (28381532259019113737048828433302317997361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28381532259019113737048828433302317997361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (28382101847722068624587890933302317997361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P00U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (28382101847722068624587890933302317997361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P00LogArgument = N3.frac (28382101847722068624587890933302317997361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28382101847722068624587890933302317997361 : Int) * 6103732857230893568861166513834025000000 = (28382101847722068624587890933302317997361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P00U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P00AtanArgument_exact : q11EdgeS000G005082P00U / q11EdgeS000G005082Y = q11EdgeS000G005082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P00U = N3.frac (168468193612382256519) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168468193612382256519 : Int) * 15625278054781481 * (754711006250000000 : Int) = (168468193612382256519 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P00U / q11EdgeS000G005082Y) = N3.frac (168468193612382256519) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P00AtanArgument = N3.frac (168468193612382256519) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168468193612382256519 : Int) * 754711006250000000 = (168468193612382256519 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P00U / q11EdgeS000G005082Y) = q11EdgeS000G005082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P00LogK : Int := 2
def q11EdgeS000G005082P00LogDown : Rat := ((639085370629 : Rat) / 549755813888)
def q11EdgeS000G005082P00LogUp : Rat := ((1278170741259 : Rat) / 1099511627776)
def q11EdgeS000G005082P00LogY : Rat := ((89329556741 : Rat) / 1188841184517)
theorem q11EdgeS000G005082P00LogK_exact : logRed q11EdgeS000G005082P00LogArgument = q11EdgeS000G005082P00LogK := by
  have hBridge1 : q11EdgeS000G005082P00LogArgument = N3.frac (28382101847722068624587890933302317997361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1609598841083487457705789139587181276241 : Int) * 28382101847722068624587890933302317997361 + (-7484567118216329116542513968279941852610 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P00LogArgument.num = (28382101847722068624587890933302317997361 : Int) ∧ q11EdgeS000G005082P00LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (1609598841083487457705789139587181276241) (-7484567118216329116542513968279941852610) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28382101847722068624587890933302317997361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28382101847722068624587890933302317997361 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28382101847722068624587890933302317997361 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28382101847722068624587890933302317997361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (28382101847722068624587890933302317997361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P00LogArgument / pow2z (2 : Int)) = N3.frac (28382101847722068624587890933302317997361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24414931428923574275444666055336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414931428923574275444666055336099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28382101847722068624587890933302317997361 : Int) * 3 ≤ (4 : Int) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12513420172528091228014991421437446007917 rfl
  have hBridge42 : (q11EdgeS000G005082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24414931428923574275444666055336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414931428923574275444666055336099999999 rfl
  have hInt45 : (2 : Int) * 24414931428923574275444666055336100000000 ≤ (28382101847722068624587890933302317997361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36316442685319057322874340689234753992083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28382101847722068624587890933302317997361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G005082P00LogDown_exact : rdn (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK) = q11EdgeS000G005082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogArgument = N3.frac (28382101847722068624587890933302317997361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28382101847722068624587890933302317997361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (28382101847722068624587890933302317997361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK) = N3.frac (28382101847722068624587890933302317997361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24414931428923574275444666055336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278170741258 : Int) * 24414931428923574275444666055336100000000 ≤ (28382101847722068624587890933302317997361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22622878382680337742769725065559782299136 rfl
  have hInt18 : (28382101847722068624587890933302317997361 : Int) * 1099511627776 < ((1278170741258 : Int)+1) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1792053046243236532674940989776317700863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK)) = N3.frac (1278170741258) 1099511627776 := root129_rdn_cert (1278170741258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P00LogDown = N3.frac (639085370629) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278170741258 : Int) * 549755813888 = (639085370629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK)) = q11EdgeS000G005082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P00LogUp_exact : rup (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK) = q11EdgeS000G005082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogArgument = N3.frac (28382101847722068624587890933302317997361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28382101847722068624587890933302317997361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (28382101847722068624587890933302317997361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK) = N3.frac (28382101847722068624587890933302317997361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24414931428923574275444666055336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278170741259 : Int)-1) * 24414931428923574275444666055336100000000 < (28382101847722068624587890933302317997361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22622878382680337742769725065559782299135 rfl
  have hInt18 : (28382101847722068624587890933302317997361 : Int) * 1099511627776 ≤ (1278170741259 : Int) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1792053046243236532674940989776317700864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK)) = N3.frac (1278170741259) 1099511627776 := root129_rup_cert (1278170741259 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P00LogUp = N3.frac (1278170741259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278170741259 : Int) * 1099511627776 = (1278170741259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P00LogArgument / pow2z q11EdgeS000G005082P00LogK)) = q11EdgeS000G005082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P00LogY_exact : logCoordinate q11EdgeS000G005082P00LogDown = q11EdgeS000G005082P00LogY := by
  have hBridge1 : q11EdgeS000G005082P00LogDown = N3.frac (639085370629) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((639085370629 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89329556741 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P00LogDown - (1 : Rat)) = N3.frac (89329556741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((639085370629 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188841184517 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P00LogDown + (1 : Rat)) = N3.frac (1188841184517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89329556741 : Int) * 549755813888 * (1188841184517 : Int) = (89329556741 : Int) * 549755813888 * (1188841184517 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P00LogDown - (1 : Rat)) / (q11EdgeS000G005082P00LogDown + (1 : Rat))) = N3.frac (89329556741) (1188841184517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P00LogDown = ((q11EdgeS000G005082P00LogDown - (1 : Rat)) / (q11EdgeS000G005082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P00LogDown = N3.frac (89329556741) (1188841184517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt23 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89329556741 : Int) * 1188841184517 = (89329556741 : Int) * 1188841184517 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P00LogDown = q11EdgeS000G005082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P00LogH0 : Rat := ((34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156 : Rat) / 34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855)
def q11EdgeS000G005082P00LogH1 : Rat := ((8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621 : Rat) / 24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695)
def q11EdgeS000G005082P00LogH2 : Rat := ((3464566123673774407460789033481531034042756100483441771285660938451746976 : Rat) / 17252944711477659958599041993290042014181804133674655707630255437415251255)
def q11EdgeS000G005082P00LogH3 : Rat := ((350315407348894463874722022958728748005665514745 : Rat) / 2441437116457971146087935688395477802359473905859)
def q11EdgeS000G005082P00LogH4 : Rat := ((192822159375426072748468 : Rat) / 1727419664671291116195131)
def q11EdgeS000G005082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P00LogP1 : Rat := ((7979769707543538541081 : Rat) / 1413343362003783640523289)
def q11EdgeS000G005082P00LogP2 : Rat := ((63676724585429490618705711812174461924648561 : Rat) / 1997539458920158210435583745050845474657751377521)
def q11EdgeS000G005082P00LogP3 : Rat := ((508125597922403136805569516547346123712206439417711289199586034441 : Rat) / 2823209134605435265952570507992915965957022494601307297612223617031586569)
def q11EdgeS000G005082P00LogP4 : Rat := ((4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721 : Rat) / 3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441)
def q11EdgeS000G005082P00LogP5 : Rat := ((32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401 : Rat) / 5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449)
def q11EdgeS000G005082P00LogP6 : Rat := ((258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481 : Rat) / 7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761)
theorem q11EdgeS000G005082P00LogH6_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 6 0 = q11EdgeS000G005082P00LogH6 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P00LogH5_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 5 1 = q11EdgeS000G005082P00LogH5 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7979769707543538541081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1413343362003783640523289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH6)) = q11EdgeS000G005082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 5 0 q11EdgeS000G005082P00LogH6 q11EdgeS000G005082P00LogH5 q11EdgeS000G005082P00LogH6_exact hBridge32
theorem q11EdgeS000G005082P00LogH4_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 4 2 = q11EdgeS000G005082P00LogH4 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH4 = N3.frac (192822159375426072748468) (1727419664671291116195131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15546776982041620045756179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7979769707543538541081 : Int) * (1 : Int) * (15546776982041620045756179 : Int) = (7979769707543538541081 : Int) * 1413343362003783640523289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH5) = N3.frac (7979769707543538541081) (15546776982041620045756179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15546776982041620045756179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1727419664671291116195131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15546776982041620045756179 + (7979769707543538541081 : Int) * 9) * (1727419664671291116195131 : Int) = (192822159375426072748468 : Int) * 9 * 15546776982041620045756179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH5)) = N3.frac (192822159375426072748468) (1727419664671291116195131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1727419664671291116195131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1727419664671291116195131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192822159375426072748468 : Int) * 1727419664671291116195131 = (192822159375426072748468 : Int) * 1727419664671291116195131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH5)) = q11EdgeS000G005082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 4 1 q11EdgeS000G005082P00LogH5 q11EdgeS000G005082P00LogH4 q11EdgeS000G005082P00LogH5_exact hBridge32
theorem q11EdgeS000G005082P00LogH3_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 3 3 = q11EdgeS000G005082P00LogH3 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH3 = N3.frac (350315407348894463874722022958728748005665514745) (2441437116457971146087935688395477802359473905859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P00LogH4 = N3.frac (192822159375426072748468) (1727419664671291116195131) := rfl
  have hInt19 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1727419664671291116195131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2441437116457971146087935688395477802359473905859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7979769707543538541081 : Int) * (192822159375426072748468 : Int) * (2441437116457971146087935688395477802359473905859 : Int) = (1538676426327157290731210330803347668597813908 : Int) * 1413343362003783640523289 * 1727419664671291116195131 := rfl
  have hBridge23 : ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH4) = N3.frac (1538676426327157290731210330803347668597813908) (2441437116457971146087935688395477802359473905859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2441437116457971146087935688395477802359473905859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2441437116457971146087935688395477802359473905859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2441437116457971146087935688395477802359473905859 + (1538676426327157290731210330803347668597813908 : Int) * 7) * (2441437116457971146087935688395477802359473905859 : Int) = (350315407348894463874722022958728748005665514745 : Int) * 7 * 2441437116457971146087935688395477802359473905859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH4)) = N3.frac (350315407348894463874722022958728748005665514745) (2441437116457971146087935688395477802359473905859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2441437116457971146087935688395477802359473905859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2441437116457971146087935688395477802359473905859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350315407348894463874722022958728748005665514745 : Int) * 2441437116457971146087935688395477802359473905859 = (350315407348894463874722022958728748005665514745 : Int) * 2441437116457971146087935688395477802359473905859 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH4)) = q11EdgeS000G005082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 3 2 q11EdgeS000G005082P00LogH4 q11EdgeS000G005082P00LogH3 q11EdgeS000G005082P00LogH4_exact hBridge32
theorem q11EdgeS000G005082P00LogH2_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 2 4 = q11EdgeS000G005082P00LogH2 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH2 = N3.frac (3464566123673774407460789033481531034042756100483441771285660938451746976) (17252944711477659958599041993290042014181804133674655707630255437415251255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P00LogH3 = N3.frac (350315407348894463874722022958728748005665514745) (2441437116457971146087935688395477802359473905859) := rfl
  have hInt19 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2441437116457971146087935688395477802359473905859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3450588942295531991719808398658008402836360826734931141526051087483050251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7979769707543538541081 : Int) * (350315407348894463874722022958728748005665514745 : Int) * (3450588942295531991719808398658008402836360826734931141526051087483050251 : Int) = (2795436275648483148196126964704526241279054749702125951921970193739345 : Int) * 1413343362003783640523289 * 2441437116457971146087935688395477802359473905859 := rfl
  have hBridge23 : ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH3) = N3.frac (2795436275648483148196126964704526241279054749702125951921970193739345) (3450588942295531991719808398658008402836360826734931141526051087483050251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3450588942295531991719808398658008402836360826734931141526051087483050251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17252944711477659958599041993290042014181804133674655707630255437415251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3450588942295531991719808398658008402836360826734931141526051087483050251 + (2795436275648483148196126964704526241279054749702125951921970193739345 : Int) * 5) * (17252944711477659958599041993290042014181804133674655707630255437415251255 : Int) = (3464566123673774407460789033481531034042756100483441771285660938451746976 : Int) * 5 * 3450588942295531991719808398658008402836360826734931141526051087483050251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH3)) = N3.frac (3464566123673774407460789033481531034042756100483441771285660938451746976) (17252944711477659958599041993290042014181804133674655707630255437415251255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17252944711477659958599041993290042014181804133674655707630255437415251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17252944711477659958599041993290042014181804133674655707630255437415251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3464566123673774407460789033481531034042756100483441771285660938451746976 : Int) * 17252944711477659958599041993290042014181804133674655707630255437415251255 = (3464566123673774407460789033481531034042756100483441771285660938451746976 : Int) * 17252944711477659958599041993290042014181804133674655707630255437415251255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH3)) = q11EdgeS000G005082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 2 3 q11EdgeS000G005082P00LogH3 q11EdgeS000G005082P00LogH2 q11EdgeS000G005082P00LogH3_exact hBridge32
theorem q11EdgeS000G005082P00LogH1_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 1 5 = q11EdgeS000G005082P00LogH1 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH1 = N3.frac (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621) (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P00LogH2 = N3.frac (3464566123673774407460789033481531034042756100483441771285660938451746976) (17252944711477659958599041993290042014181804133674655707630255437415251255) := rfl
  have hInt19 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17252944711477659958599041993290042014181804133674655707630255437415251255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7979769707543538541081 : Int) * (3464566123673774407460789033481531034042756100483441771285660938451746976 : Int) * (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) = (27646439803473525783347777877105682602406446313829041697836822179292664624494547918250793521056 : Int) * 1413343362003783640523289 * 17252944711477659958599041993290042014181804133674655707630255437415251255 := rfl
  have hBridge23 : ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH2) = N3.frac (27646439803473525783347777877105682602406446313829041697836822179292664624494547918250793521056) (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 + (27646439803473525783347777877105682602406446313829041697836822179292664624494547918250793521056 : Int) * 3) * (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) = (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621 : Int) * 3 * 24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH2)) = N3.frac (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621) (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621 : Int) * 24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 = (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621 : Int) * 24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH2)) = q11EdgeS000G005082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 1 4 q11EdgeS000G005082P00LogH2 q11EdgeS000G005082P00LogH1 q11EdgeS000G005082P00LogH2_exact hBridge32
theorem q11EdgeS000G005082P00LogH0_exact : hsum (q11EdgeS000G005082P00LogY ^ 2) 0 6 = q11EdgeS000G005082P00LogH0 := by
  have hBridge1 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt2 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge6 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge8 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P00LogH0 = N3.frac (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156) (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P00LogH1 = N3.frac (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621) (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695) := rfl
  have hInt19 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7979769707543538541081 : Int) * (8155758067465218477295201890952411116858336030882671358019887872333741614321084510867603331513621 : Int) * (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) = (65081071168812781522656560168731125967685812861720663144342876097807589611036154650986313403839354918036975749819564301 : Int) * 1413343362003783640523289 * 24384334882985234854535562339225916302767788753706526948966153150463346849089769888848057613977695 := rfl
  have hBridge23 : ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH1) = N3.frac (65081071168812781522656560168731125967685812861720663144342876097807589611036154650986313403839354918036975749819564301) (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 + (65081071168812781522656560168731125967685812861720663144342876097807589611036154650986313403839354918036975749819564301 : Int) * 1) * (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) = (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156 : Int) * 1 * 34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH1)) = N3.frac (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156) (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156 : Int) * 34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 = (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156 : Int) * 34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P00LogY ^ 2) * q11EdgeS000G005082P00LogH1)) = q11EdgeS000G005082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 0 5 q11EdgeS000G005082P00LogH1 q11EdgeS000G005082P00LogH0 q11EdgeS000G005082P00LogH1_exact hBridge32
theorem q11EdgeS000G005082P00LogP0_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P00LogP0 := by
  have hBridge1 : q11EdgeS000G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P00LogP1_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P00LogP1 := by
  have hBridge1 : q11EdgeS000G005082P00LogP1 = N3.frac (7979769707543538541081) (1413343362003783640523289) := rfl
  have hBridge2 : q11EdgeS000G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt4 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge8 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge10 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7979769707543538541081 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1 * 1413343362003783640523289 := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogP0 * (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7979769707543538541081 : Int) * 1413343362003783640523289 = (7979769707543538541081 : Int) * 1413343362003783640523289 := rfl
  have hBridge19 : (q11EdgeS000G005082P00LogP0 * (q11EdgeS000G005082P00LogY ^ 2)) = q11EdgeS000G005082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 0 q11EdgeS000G005082P00LogP0 q11EdgeS000G005082P00LogP1 q11EdgeS000G005082P00LogP0_exact hBridge19
theorem q11EdgeS000G005082P00LogP2_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P00LogP2 := by
  have hBridge1 : q11EdgeS000G005082P00LogP2 = N3.frac (63676724585429490618705711812174461924648561) (1997539458920158210435583745050845474657751377521) := rfl
  have hBridge2 : q11EdgeS000G005082P00LogP1 = N3.frac (7979769707543538541081) (1413343362003783640523289) := rfl
  have hBridge3 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt4 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge8 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge10 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge9.trans hBridge8
  have hInt11 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1997539458920158210435583745050845474657751377521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7979769707543538541081 : Int) * (7979769707543538541081 : Int) * (1997539458920158210435583745050845474657751377521 : Int) = (63676724585429490618705711812174461924648561 : Int) * 1413343362003783640523289 * 1413343362003783640523289 := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogP1 * (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (63676724585429490618705711812174461924648561) (1997539458920158210435583745050845474657751377521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1997539458920158210435583745050845474657751377521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997539458920158210435583745050845474657751377521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63676724585429490618705711812174461924648561 : Int) * 1997539458920158210435583745050845474657751377521 = (63676724585429490618705711812174461924648561 : Int) * 1997539458920158210435583745050845474657751377521 := rfl
  have hBridge19 : (q11EdgeS000G005082P00LogP1 * (q11EdgeS000G005082P00LogY ^ 2)) = q11EdgeS000G005082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 1 q11EdgeS000G005082P00LogP1 q11EdgeS000G005082P00LogP2 q11EdgeS000G005082P00LogP1_exact hBridge19
theorem q11EdgeS000G005082P00LogP3_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P00LogP3 := by
  have hBridge1 : q11EdgeS000G005082P00LogP3 = N3.frac (508125597922403136805569516547346123712206439417711289199586034441) (2823209134605435265952570507992915965957022494601307297612223617031586569) := rfl
  have hBridge2 : q11EdgeS000G005082P00LogP2 = N3.frac (63676724585429490618705711812174461924648561) (1997539458920158210435583745050845474657751377521) := rfl
  have hBridge3 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt4 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge8 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge10 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge9.trans hBridge8
  have hInt11 : (1997539458920158210435583745050845474657751377521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2823209134605435265952570507992915965957022494601307297612223617031586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63676724585429490618705711812174461924648561 : Int) * (7979769707543538541081 : Int) * (2823209134605435265952570507992915965957022494601307297612223617031586569 : Int) = (508125597922403136805569516547346123712206439417711289199586034441 : Int) * 1997539458920158210435583745050845474657751377521 * 1413343362003783640523289 := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogP2 * (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (508125597922403136805569516547346123712206439417711289199586034441) (2823209134605435265952570507992915965957022494601307297612223617031586569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2823209134605435265952570507992915965957022494601307297612223617031586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2823209134605435265952570507992915965957022494601307297612223617031586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (508125597922403136805569516547346123712206439417711289199586034441 : Int) * 2823209134605435265952570507992915965957022494601307297612223617031586569 = (508125597922403136805569516547346123712206439417711289199586034441 : Int) * 2823209134605435265952570507992915965957022494601307297612223617031586569 := rfl
  have hBridge19 : (q11EdgeS000G005082P00LogP2 * (q11EdgeS000G005082P00LogY ^ 2)) = q11EdgeS000G005082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 2 q11EdgeS000G005082P00LogP2 q11EdgeS000G005082P00LogP3 q11EdgeS000G005082P00LogP2_exact hBridge19
theorem q11EdgeS000G005082P00LogP4_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P00LogP4 := by
  have hBridge1 : q11EdgeS000G005082P00LogP4 = N3.frac (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721) (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441) := rfl
  have hBridge2 : q11EdgeS000G005082P00LogP3 = N3.frac (508125597922403136805569516547346123712206439417711289199586034441) (2823209134605435265952570507992915965957022494601307297612223617031586569) := rfl
  have hBridge3 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt4 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge8 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge10 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge9.trans hBridge8
  have hInt11 : (2823209134605435265952570507992915965957022494601307297612223617031586569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (508125597922403136805569516547346123712206439417711289199586034441 : Int) * (7979769707543538541081 : Int) * (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 : Int) = (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721 : Int) * 2823209134605435265952570507992915965957022494601307297612223617031586569 * 1413343362003783640523289 := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogP3 * (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721) (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721 : Int) * 3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 = (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721 : Int) * 3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 := rfl
  have hBridge19 : (q11EdgeS000G005082P00LogP3 * (q11EdgeS000G005082P00LogY ^ 2)) = q11EdgeS000G005082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 3 q11EdgeS000G005082P00LogP3 q11EdgeS000G005082P00LogP4 q11EdgeS000G005082P00LogP3_exact hBridge19
theorem q11EdgeS000G005082P00LogP5_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P00LogP5 := by
  have hBridge1 : q11EdgeS000G005082P00LogP5 = N3.frac (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401) (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449) := rfl
  have hBridge2 : q11EdgeS000G005082P00LogP4 = N3.frac (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721) (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441) := rfl
  have hBridge3 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt4 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge8 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge10 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge9.trans hBridge8
  have hInt11 : (3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4054725253928640533903514182651985139022010331740656492819369319856157144176203359370721 : Int) * (7979769707543538541081 : Int) * (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 : Int) = (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401 : Int) * 3990163889943038430742182928236968122271092705151977137103552333712184029851053254538773064105441 * 1413343362003783640523289 := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogP4 * (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401) (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401 : Int) * 5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 = (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401 : Int) * 5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 := rfl
  have hBridge19 : (q11EdgeS000G005082P00LogP4 * (q11EdgeS000G005082P00LogY ^ 2)) = q11EdgeS000G005082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 4 q11EdgeS000G005082P00LogP4 q11EdgeS000G005082P00LogP5 q11EdgeS000G005082P00LogP4_exact hBridge19
theorem q11EdgeS000G005082P00LogP6_exact : (q11EdgeS000G005082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P00LogP6 := by
  have hBridge1 : q11EdgeS000G005082P00LogP6 = N3.frac (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481) (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761) := rfl
  have hBridge2 : q11EdgeS000G005082P00LogP5 = N3.frac (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401) (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449) := rfl
  have hBridge3 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hInt4 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge8 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge10 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge9.trans hBridge8
  have hInt11 : (5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32355773753711547921140229475050772952639673813477627720554891578793566529102045936298722968098679842567089401 : Int) * (7979769707543538541081 : Int) * (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 : Int) = (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481 : Int) * 5639471647158189269988913924745937249016693923713514696839108654833027565962103531149491989710556395263253928727912115449 * 1413343362003783640523289 := rfl
  have hBridge15 : (q11EdgeS000G005082P00LogP5 * (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481) (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481 : Int) * 7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 = (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481 : Int) * 7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 := rfl
  have hBridge19 : (q11EdgeS000G005082P00LogP5 * (q11EdgeS000G005082P00LogY ^ 2)) = q11EdgeS000G005082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00LogY ^ 2) 5 q11EdgeS000G005082P00LogP5 q11EdgeS000G005082P00LogP6 q11EdgeS000G005082P00LogP5_exact hBridge19
def q11EdgeS000G005082P00LogPositive : QI := ⟨((844896731693 : Rat) / 549755813888), ((422448365847 : Rat) / 274877906944)⟩
theorem q11EdgeS000G005082P00LogPositive_exact : logPos q11EdgeS000G005082P00LogArgument q11EdgeS000G005082P00LogK = q11EdgeS000G005082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P00LogArgument q11EdgeS000G005082P00LogK q11EdgeS000G005082P00LogDown q11EdgeS000G005082P00LogUp q11EdgeS000G005082P00LogY q11EdgeS000G005082P00LogH0 q11EdgeS000G005082P00LogP6 q11EdgeS000G005082P00LogPositive
    q11EdgeS000G005082P00LogDown_exact q11EdgeS000G005082P00LogUp_exact q11EdgeS000G005082P00LogY_exact q11EdgeS000G005082P00LogH0_exact q11EdgeS000G005082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00LogDown = N3.frac (639085370629) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082P00LogUp = N3.frac (1278170741259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P00LogY = N3.frac (89329556741) (1188841184517) := rfl
  have hBridge7 : q11EdgeS000G005082P00LogH0 = N3.frac (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156) (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855) := rfl
  have hBridge8 : q11EdgeS000G005082P00LogP6 = N3.frac (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481) (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (639085370629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639085370628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188841184517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188841184516 rfl
  have hInt15 : (0 : Int) * 1188841184517 ≤ (89329556741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89329556741 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G005082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89329556741 : Int) * (34528518914913302764788241655838347647736370902222088254938895766744087159379446622786770694968350659304588762420393603156 : Int) * (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) = (3084417289592439630422863409844831470122150024719469395753073762883250634730035787439411656340331283419534021454303518868677338674596 : Int) * 1188841184517 * 34463437843744489983265585095669616521768685089360367591794552890646279569768410468135784381564511304386551786670574038855 := rfl
  have hBridge21 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0) = N3.frac (3084417289592439630422863409844831470122150024719469395753073762883250634730035787439411656340331283419534021454303518868677338674596) (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3084417289592439630422863409844831470122150024719469395753073762883250634730035787439411656340331283419534021454303518868677338674596 : Int) * (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) = (6168834579184879260845726819689662940244300049438938791506147525766501269460071574878823312680662566839068042908607037737354677349192 : Int) * 1 * 40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) = N3.frac (6168834579184879260845726819689662940244300049438938791506147525766501269460071574878823312680662566839068042908607037737354677349192) (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9475670332902112189256031015065940300156441559329373157575345121602646334032036369781965522616504257128521383310440101882251079427084813502422597363681164437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89329556741 : Int) * (258191623263999698978832913829997449061295666402229085019164734537389555119933227983495840220807025337492131663331594041884038182481 : Int) * (9475670332902112189256031015065940300156441559329373157575345121602646334032036369781965522616504257128521383310440101882251079427084813502422597363681164437 : Int) = (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * 1188841184517 * 7970509817719570702132584399148300506551739881045476667365212748698678445980568934605491748698928841155603146091036896105026762044597857341191761 := rfl
  have hBridge31 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) = N3.frac (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421) (9475670332902112189256031015065940300156441559329373157575345121602646334032036369781965522616504257128521383310440101882251079427084813502422597363681164437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188841184517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89329556741 : Int) * (89329556741 : Int) * (1413343362003783640523289 : Int) = (7979769707543538541081 : Int) * 1188841184517 * 1188841184517 := rfl
  have hBridge36 : (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) = N3.frac (7979769707543538541081) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G005082P00LogY ^ 2) = (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogY) := pow_two q11EdgeS000G005082P00LogY
  have hBridge38 : (q11EdgeS000G005082P00LogY ^ 2) = N3.frac (7979769707543538541081) (1413343362003783640523289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1413343362003783640523289 - (7979769707543538541081 : Int) * 1) * (1413343362003783640523289 : Int) = (1405363592296240101982208 : Int) * 1 * 1413343362003783640523289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2)) = N3.frac (1405363592296240101982208) (1413343362003783640523289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9475670332902112189256031015065940300156441559329373157575345121602646334032036369781965522616504257128521383310440101882251079427084813502422597363681164437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1413343362003783640523289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9422170476381783587006912168401751438242759861406441219216078043134132618723544120707676476967250780468415664187367019123650792778106391179295299562492657664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1405363592296240101982208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * 1413343362003783640523289 * (9422170476381783587006912168401751438242759861406441219216078043134132618723544120707676476967250780468415664187367019123650792778106391179295299562492657664 : Int) = (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * 9475670332902112189256031015065940300156441559329373157575345121602646334032036369781965522616504257128521383310440101882251079427084813502422597363681164437 * (1405363592296240101982208 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))) = N3.frac (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421) (9422170476381783587006912168401751438242759861406441219216078043134132618723544120707676476967250780468415664187367019123650792778106391179295299562492657664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9422170476381783587006912168401751438242759861406441219216078043134132618723544120707676476967250780468415664187367019123650792778106391179295299562492657664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * (4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 : Int) = (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * 1 * 9422170476381783587006912168401751438242759861406441219216078043134132618723544120707676476967250780468415664187367019123650792778106391179295299562492657664 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2)))) = N3.frac (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421) (4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G005082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G005082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G005082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G005082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278170741259 : Int) * 549755813888 - (639085370629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G005082P00LogUp - q11EdgeS000G005082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278170741258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (639085370629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1278170741258 : Int) = (1 : Int) * 1099511627776 * (639085370629 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G005082P00LogUp - q11EdgeS000G005082P00LogDown) / q11EdgeS000G005082P00LogDown) = N3.frac (1) (1278170741258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6168834579184879260845726819689662940244300049438938791506147525766501269460071574878823312680662566839068042908607037737354677349192 : Int) * 4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 - (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * 40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035) * (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) = (39012549860179100879429676644803759209610336343726849284775510130343843248104275427486790293835110838968277630721875621198398535620036729061977181666751298557 : Int) * 40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 * 4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) = N3.frac (39012549860179100879429676644803759209610336343726849284775510130343843248104275427486790293835110838968277630721875621198398535620036729061977181666751298557) (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G005082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39012549860179100879429676644803759209610336343726849284775510130343843248104275427486790293835110838968277630721875621198398535620036729061977181666751298557 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760) * (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 : Int) = (37976727427047210135546608139556787228001682410037196818424313932947635606127296609396105079426134790373376713912067039750434500634705475449605185965018596582339800776505709 : Int) * 259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogK : Rat) * L2.lo)) = N3.frac (37976727427047210135546608139556787228001682410037196818424313932947635606127296609396105079426134790373376713912067039750434500634705475449605185965018596582339800776505709) (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6168834579184879260845726819689662940244300049438938791506147525766501269460071574878823312680662566839068042908607037737354677349192 : Int) * 4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 + (23064143260412356732536574533935120753806268418855330379099989226283942650106822349282980670542051138696928050060622339062457719364147001654421 : Int) * 40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035) * (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) = (39012549860181637935188322004044338232809069207009767974301584216685544246919166661178302044293531966842037256347132283283905204077333599411107237836933284867 : Int) * 40971554268685203830397499692936927673026637097512735401703574988224329373382614244306808388974061916757144964110607932020726982408035 * 4711085238190891793503456084200875719121379930703220609608039021567066309361772060353838238483625390234207832093683509561825396389053195589647649781246328832 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) = N3.frac (39012549860181637935188322004044338232809069207009767974301584216685544246919166661178302044293531966842037256347132283283905204077333599411107237836933284867) (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278170741258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((39012549860181637935188322004044338232809069207009767974301584216685544246919166661178302044293531966842037256347132283283905204077333599411107237836933284867 : Int) * 1278170741258 + (1 : Int) * 259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760) * (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) = (39012549860384357086657458557815328405833326143831182513698204767526422902323501217073584541531104250488378169796445449102359654400836309459399781692755395587 : Int) * 259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 * 1278170741258 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogUp - q11EdgeS000G005082P00LogDown) / q11EdgeS000G005082P00LogDown)) = N3.frac (39012549860384357086657458557815328405833326143831182513698204767526422902323501217073584541531104250488378169796445449102359654400836309459399781692755395587) (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G005082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39012549860384357086657458557815328405833326143831182513698204767526422902323501217073584541531104250488378169796445449102359654400836309459399781692755395587 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760) * (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 : Int) = (37976727427066784892907638841118959859599999553417021414641092347631924958665988137903258737503926799551445136735760183674167637795112042684524103967032751831445372664088211 : Int) * 259109688100499048642690084631048164551675896188677133528442146186188647014897463319461103116599396462881430765152593025900396801397925757430620737968548085760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogUp - q11EdgeS000G005082P00LogDown) / q11EdgeS000G005082P00LogDown)) + ((q11EdgeS000G005082P00LogK : Rat) * L2.hi)) = N3.frac (37976727427066784892907638841118959859599999553417021414641092347631924958665988137903258737503926799551445136735760183674167637795112042684524103967032751831445372664088211) (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689793463386 : Int) * 24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 ≤ (37976727427047210135546608139556787228001682410037196818424313932947635606127296609396105079426134790373376713912067039750434500634705475449605185965018596582339800776505709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13856965890277239127568706843593835043582980163894836817452132700416916142966901140252170065893961808336647188926344772805047557941810125592492369692368766527340879946973184 rfl
  have hInt114 : (37976727427047210135546608139556787228001682410037196818424313932947635606127296609396105079426134790373376713912067039750434500634705475449605185965018596582339800776505709 : Int) * 1099511627776 < ((1689793463386 : Int)+1) * 24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10853659577070768898810886493565146713740847216159363691470648880144592704736790658860255081791985272550330079784038930989469654105568963517941279177007233472659120053026815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogK : Rat) * L2.lo))) = N3.frac (1689793463386) 1099511627776 := root129_rdn_cert (1689793463386 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689793463388 : Int)-1) * 24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 < (37976727427066784892907638841118959859599999553417021414641092347631924958665988137903258737503926799551445136735760183674167637795112042684524103967032751831445372664088211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10669013752276335884924809742218108186096476807512602400753078263457247825305235194805768165551558145833548855730826306880229504320517956253312205360634880714562535461748735 rfl
  have hInt118 : (37976727427066784892907638841118959859599999553417021414641092347631924958665988137903258737503926799551445136735760183674167637795112042684524103967032751831445372664088211 : Int) * 1099511627776 ≤ (1689793463388 : Int) * 24710625467348008026379593337158981757323827380054200508922781580561508847703691799112425147685947080886977268710383703794517212047379089110433648869376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14041611715071672141454783594940873571227350572541598108169703317104261022398456604306656982134388935053428412979557396914287707726861132857121443508741119285437464538251264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogUp - q11EdgeS000G005082P00LogDown) / q11EdgeS000G005082P00LogDown)) + ((q11EdgeS000G005082P00LogK : Rat) * L2.hi))) = N3.frac (1689793463388) 1099511627776 := root129_rup_cert (1689793463388 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G005082P00LogPositive.lo = N3.frac (844896731693) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G005082P00LogPositive.hi = N3.frac (422448365847) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689793463386 : Int) * 549755813888 = (844896731693 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogK : Rat) * L2.lo))) = q11EdgeS000G005082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689793463388 : Int) * 274877906944 = (422448365847 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P00LogY * q11EdgeS000G005082P00LogP6) / ((1 : Rat) - (q11EdgeS000G005082P00LogY ^ 2))))) + ((q11EdgeS000G005082P00LogUp - q11EdgeS000G005082P00LogDown) / q11EdgeS000G005082P00LogDown)) + ((q11EdgeS000G005082P00LogK : Rat) * L2.hi))) = q11EdgeS000G005082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G005082P00LogValue : QI := ⟨((844896731693 : Rat) / 549755813888), ((422448365847 : Rat) / 274877906944)⟩
theorem q11EdgeS000G005082P00LogValue_exact : logI q11EdgeS000G005082P00LogArgument = q11EdgeS000G005082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P00LogArgument q11EdgeS000G005082P00LogK q11EdgeS000G005082P00LogPositive q11EdgeS000G005082P00LogValue q11EdgeS000G005082P00LogK_exact q11EdgeS000G005082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00LogArgument = N3.frac (28382101847722068624587890933302317997361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (28382101847722068624587890933302317997361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28382101847722068624587890933302317997360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P00LogPositive.lo = N3.frac (844896731693) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082P00LogPositive.hi = N3.frac (422448365847) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G005082P00LogValue.lo = N3.frac (844896731693) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082P00LogValue.hi = N3.frac (422448365847) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844896731693 : Int) * 549755813888 = (844896731693 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082P00LogPositive.lo = q11EdgeS000G005082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422448365847 : Int) * 274877906944 = (422448365847 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G005082P00LogPositive.hi = q11EdgeS000G005082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P00AtanMagnitude : Rat := ((168468193612382256519 : Rat) / 754711006250000000)
def q11EdgeS000G005082P00AtanReduced : Rat := ((754711006250000000 : Rat) / 168468193612382256519)
def q11EdgeS000G005082P00AtanRatio : Rat := ((754711006250000000 : Rat) / 168468193612382256519)
def q11EdgeS000G005082P00AtanDown : Rat := ((1231409783 : Rat) / 274877906944)
def q11EdgeS000G005082P00AtanUp : Rat := ((4925639133 : Rat) / 1099511627776)
def q11EdgeS000G005082P00AtanIndex : Nat := 0
theorem q11EdgeS000G005082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P00AtanArgument = q11EdgeS000G005082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P00AtanArgument = N3.frac (168468193612382256519) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (168468193612382256519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168468193612382256519 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P00AtanMagnitude = N3.frac (168468193612382256519) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168468193612382256519 : Int) * 754711006250000000 = (168468193612382256519 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082P00AtanArgument = q11EdgeS000G005082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P00AtanMagnitude = q11EdgeS000G005082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P00AtanMagnitude = N3.frac (168468193612382256519) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (168468193612382256519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167713482606132256518 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (168468193612382256519 : Int) = (754711006250000000 : Int) * 1 * (168468193612382256519 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P00AtanMagnitude) = N3.frac (754711006250000000) (168468193612382256519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P00AtanReduced = N3.frac (754711006250000000) (168468193612382256519) := rfl
  have hInt14 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 168468193612382256519 = (754711006250000000 : Int) * 168468193612382256519 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P00AtanMagnitude) = q11EdgeS000G005082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P00AtanIndex_exact : atIdx q11EdgeS000G005082P00AtanReduced = q11EdgeS000G005082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P00AtanReduced = N3.frac (754711006250000000) (168468193612382256519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168468193612382256519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168468193612382256518 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 168468193612382256519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162430505562382256518 rfl
  have hBridge13 : q11EdgeS000G005082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P00AtanIndex]
theorem q11EdgeS000G005082P00AtanRatio_exact : (q11EdgeS000G005082P00AtanReduced - (q11EdgeS000G005082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P00AtanReduced * ((q11EdgeS000G005082P00AtanIndex : Rat) / 4)) = q11EdgeS000G005082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P00AtanReduced = N3.frac (754711006250000000) (168468193612382256519) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 168468193612382256519) * (168468193612382256519 : Int) = (754711006250000000 : Int) * 168468193612382256519 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P00AtanReduced - ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (168468193612382256519) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168468193612382256519 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P00AtanReduced * ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P00AtanReduced * ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (168468193612382256519 : Int) = (754711006250000000 : Int) * 168468193612382256519 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P00AtanReduced - ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P00AtanReduced * ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (168468193612382256519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P00AtanRatio = N3.frac (754711006250000000) (168468193612382256519) := rfl
  have hInt35 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168468193612382256519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 168468193612382256519 = (754711006250000000 : Int) * 168468193612382256519 := rfl
  have hBridge38 : ((q11EdgeS000G005082P00AtanReduced - ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P00AtanReduced * ((q11EdgeS000G005082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P00AtanDown_exact : rdn q11EdgeS000G005082P00AtanRatio = q11EdgeS000G005082P00AtanDown := by
  have hBridge1 : q11EdgeS000G005082P00AtanRatio = N3.frac (754711006250000000) (168468193612382256519) := rfl
  have hInt2 : 0 < (168468193612382256519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4925639132 : Int) * 168468193612382256519 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27897927147551498492 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((4925639132 : Int)+1) * 168468193612382256519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140570266464830758026 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P00AtanRatio) = N3.frac (4925639132) 1099511627776 := root129_rdn_cert (4925639132 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4925639132 : Int) * 274877906944 = (1231409783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P00AtanRatio) = q11EdgeS000G005082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P00AtanUp_exact : rup q11EdgeS000G005082P00AtanRatio = q11EdgeS000G005082P00AtanUp := by
  have hBridge1 : q11EdgeS000G005082P00AtanRatio = N3.frac (754711006250000000) (168468193612382256519) := rfl
  have hInt2 : 0 < (168468193612382256519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4925639133 : Int)-1) * 168468193612382256519 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27897927147551498491 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (4925639133 : Int) * 168468193612382256519 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140570266464830758027 rfl
  have hBridge5 : (rup q11EdgeS000G005082P00AtanRatio) = N3.frac (4925639133) 1099511627776 := root129_rup_cert (4925639133 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P00AtanUp = N3.frac (4925639133) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4925639133 : Int) * 1099511627776 = (4925639133 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P00AtanRatio) = q11EdgeS000G005082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P00AtanH0 : Rat := ((8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G005082P00AtanH1 : Rat := ((37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G005082P00AtanH2 : Rat := ((298927603525646029568158889137379430178628710297862446270829870918024053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G005082P00AtanH3 : Rat := ((565181264282916706056467039667982198335058217119 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G005082P00AtanH4 : Rat := ((831122853654574544646695 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G005082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P00AtanP1 : Rat := ((1516370053668107089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G005082P00AtanP2 : Rat := ((2299378139661417973359578516372053921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G005082P00AtanP3 : Rat := ((3486708153041656609717842070722300324745899599110345969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G005082P00AtanP4 : Rat := ((5287139829152803378806872189083000868948865183985371715708746592131474241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G005082P00AtanP5 : Rat := ((8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G005082P00AtanP6 : Rat := ((12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G005082P00AtanH6_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 6 0 = q11EdgeS000G005082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P00AtanH5_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 5 1 = q11EdgeS000G005082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1516370053668107089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH6)) = q11EdgeS000G005082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P00AtanDown ^ 2) 5 0 q11EdgeS000G005082P00AtanH6 q11EdgeS000G005082P00AtanH5 q11EdgeS000G005082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38bc0362d5c33a09 : q11EdgeS000G005082P00AtanH4 = N3.frac (831122853654574544646695) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanH4_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 4 2 = q11EdgeS000G005082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH4 = N3.frac (831122853654574544646695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_38bc0362d5c33a09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1516370053668107089 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1516370053668107089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH5) = N3.frac (-1516370053668107089) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1516370053668107089 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831122853654574544646695 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH5)) = N3.frac (831122853654574544646695) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831122853654574544646695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831122853654574544646695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH5)) = q11EdgeS000G005082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P00AtanDown ^ 2) 4 1 q11EdgeS000G005082P00AtanH5 q11EdgeS000G005082P00AtanH4 q11EdgeS000G005082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_690ee5c5cf8e59df : q11EdgeS000G005082P00AtanH3 = N3.frac (565181264282916706056467039667982198335058217119) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanH3_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 3 3 = q11EdgeS000G005082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH3 = N3.frac (565181264282916706056467039667982198335058217119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_690ee5c5cf8e59df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P00AtanH4 = N3.frac (831122853654574544646695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_38bc0362d5c33a09
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1516370053668107089 : Int) * (831122853654574544646695 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-1260289806200977516314890573982238929920855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH4) = N3.frac (-1260289806200977516314890573982238929920855) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-1260289806200977516314890573982238929920855 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565181264282916706056467039667982198335058217119 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH4)) = N3.frac (565181264282916706056467039667982198335058217119) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565181264282916706056467039667982198335058217119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565181264282916706056467039667982198335058217119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH4)) = q11EdgeS000G005082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P00AtanDown ^ 2) 3 2 q11EdgeS000G005082P00AtanH4 q11EdgeS000G005082P00AtanH3 q11EdgeS000G005082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d83209a8f5a853f4 : q11EdgeS000G005082P00AtanH2 = N3.frac (298927603525646029568158889137379430178628710297862446270829870918024053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanH2_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 2 4 = q11EdgeS000G005082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH2 = N3.frac (298927603525646029568158889137379430178628710297862446270829870918024053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d83209a8f5a853f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P00AtanH3 = N3.frac (565181264282916706056467039667982198335058217119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_690ee5c5cf8e59df
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1516370053668107089 : Int) * (565181264282916706056467039667982198335058217119 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-857023944052895021794829498846946131989411853484279929391905056591 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH3) = N3.frac (-857023944052895021794829498846946131989411853484279929391905056591) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-857023944052895021794829498846946131989411853484279929391905056591 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298927603525646029568158889137379430178628710297862446270829870918024053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH3)) = N3.frac (298927603525646029568158889137379430178628710297862446270829870918024053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298927603525646029568158889137379430178628710297862446270829870918024053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298927603525646029568158889137379430178628710297862446270829870918024053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH3)) = q11EdgeS000G005082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P00AtanDown ^ 2) 2 3 q11EdgeS000G005082P00AtanH3 q11EdgeS000G005082P00AtanH2 q11EdgeS000G005082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00a56ffcfaa9bca6 : q11EdgeS000G005082P00AtanH1 = N3.frac (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanH1_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 1 5 = q11EdgeS000G005082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH1 = N3.frac (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_00a56ffcfaa9bca6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P00AtanH2 = N3.frac (298927603525646029568158889137379430178628710297862446270829870918024053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d83209a8f5a853f4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1516370053668107089 : Int) * (298927603525646029568158889137379430178628710297862446270829870918024053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-453284866201062507728774167492859733332125309086813701087337145618370342576171616681811717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH2) = N3.frac (-453284866201062507728774167492859733332125309086813701087337145618370342576171616681811717) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-453284866201062507728774167492859733332125309086813701087337145618370342576171616681811717 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH2)) = N3.frac (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH2)) = q11EdgeS000G005082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P00AtanDown ^ 2) 1 4 q11EdgeS000G005082P00AtanH2 q11EdgeS000G005082P00AtanH1 q11EdgeS000G005082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6e8219aa841b4443 : q11EdgeS000G005082P00AtanH0 = N3.frac (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanH0_exact : hsum (-q11EdgeS000G005082P00AtanDown ^ 2) 0 6 = q11EdgeS000G005082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge8 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (-1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P00AtanH0 = N3.frac (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6e8219aa841b4443
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P00AtanH1 = N3.frac (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_00a56ffcfaa9bca6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1516370053668107089 : Int) * (37643971557795101811733147547637815556497803789637415098054788166923348049283886158652501696763 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-57082191171374455353275469698564033653070589004646750707808161096227364213144857217782746122567815309630888652907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH1) = N3.frac (-57082191171374455353275469698564033653070589004646750707808161096227364213144857217782746122567815309630888652907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-57082191171374455353275469698564033653070589004646750707808161096227364213144857217782746122567815309630888652907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH1)) = N3.frac (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P00AtanDown ^ 2)) * q11EdgeS000G005082P00AtanH1)) = q11EdgeS000G005082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P00AtanDown ^ 2) 0 5 q11EdgeS000G005082P00AtanH1 q11EdgeS000G005082P00AtanH0 q11EdgeS000G005082P00AtanH1_exact hBridge33
theorem q11EdgeS000G005082P00AtanP0_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_34c1da508da77d7c : q11EdgeS000G005082P00AtanP1 = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanP1_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP1 = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_34c1da508da77d7c
  have hBridge2 : q11EdgeS000G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge10 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1516370053668107089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00AtanP0 * (q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1516370053668107089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1516370053668107089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P00AtanP0 * (q11EdgeS000G005082P00AtanDown ^ 2)) = q11EdgeS000G005082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00AtanDown ^ 2) 0 q11EdgeS000G005082P00AtanP0 q11EdgeS000G005082P00AtanP1 q11EdgeS000G005082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4a5c18145d67dca : q11EdgeS000G005082P00AtanP2 = N3.frac (2299378139661417973359578516372053921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanP2_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP2 = N3.frac (2299378139661417973359578516372053921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4a5c18145d67dca
  have hBridge2 : q11EdgeS000G005082P00AtanP1 = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_34c1da508da77d7c
  have hBridge3 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge10 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1516370053668107089 : Int) * (1516370053668107089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2299378139661417973359578516372053921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00AtanP1 * (q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (2299378139661417973359578516372053921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2299378139661417973359578516372053921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2299378139661417973359578516372053921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P00AtanP1 * (q11EdgeS000G005082P00AtanDown ^ 2)) = q11EdgeS000G005082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00AtanDown ^ 2) 1 q11EdgeS000G005082P00AtanP1 q11EdgeS000G005082P00AtanP2 q11EdgeS000G005082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5dcac8c6da2a0d98 : q11EdgeS000G005082P00AtanP3 = N3.frac (3486708153041656609717842070722300324745899599110345969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanP3_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP3 = N3.frac (3486708153041656609717842070722300324745899599110345969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5dcac8c6da2a0d98
  have hBridge2 : q11EdgeS000G005082P00AtanP2 = N3.frac (2299378139661417973359578516372053921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4a5c18145d67dca
  have hBridge3 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge10 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2299378139661417973359578516372053921 : Int) * (1516370053668107089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3486708153041656609717842070722300324745899599110345969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00AtanP2 * (q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (3486708153041656609717842070722300324745899599110345969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3486708153041656609717842070722300324745899599110345969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3486708153041656609717842070722300324745899599110345969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P00AtanP2 * (q11EdgeS000G005082P00AtanDown ^ 2)) = q11EdgeS000G005082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00AtanDown ^ 2) 2 q11EdgeS000G005082P00AtanP2 q11EdgeS000G005082P00AtanP3 q11EdgeS000G005082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c0709a20d924ca9 : q11EdgeS000G005082P00AtanP4 = N3.frac (5287139829152803378806872189083000868948865183985371715708746592131474241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanP4_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP4 = N3.frac (5287139829152803378806872189083000868948865183985371715708746592131474241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0c0709a20d924ca9
  have hBridge2 : q11EdgeS000G005082P00AtanP3 = N3.frac (3486708153041656609717842070722300324745899599110345969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5dcac8c6da2a0d98
  have hBridge3 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge10 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3486708153041656609717842070722300324745899599110345969 : Int) * (1516370053668107089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5287139829152803378806872189083000868948865183985371715708746592131474241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00AtanP3 * (q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (5287139829152803378806872189083000868948865183985371715708746592131474241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5287139829152803378806872189083000868948865183985371715708746592131474241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5287139829152803378806872189083000868948865183985371715708746592131474241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P00AtanP3 * (q11EdgeS000G005082P00AtanDown ^ 2)) = q11EdgeS000G005082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00AtanDown ^ 2) 3 q11EdgeS000G005082P00AtanP3 q11EdgeS000G005082P00AtanP4 q11EdgeS000G005082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12cd55336c6ae6c7 : q11EdgeS000G005082P00AtanP5 = N3.frac (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanP5_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP5 = N3.frac (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12cd55336c6ae6c7
  have hBridge2 : q11EdgeS000G005082P00AtanP4 = N3.frac (5287139829152803378806872189083000868948865183985371715708746592131474241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0c0709a20d924ca9
  have hBridge3 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge10 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5287139829152803378806872189083000868948865183985371715708746592131474241 : Int) * (1516370053668107089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00AtanP4 * (q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P00AtanP4 * (q11EdgeS000G005082P00AtanDown ^ 2)) = q11EdgeS000G005082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00AtanDown ^ 2) 4 q11EdgeS000G005082P00AtanP4 q11EdgeS000G005082P00AtanP5 q11EdgeS000G005082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93f00878fede5a42 : q11EdgeS000G005082P00AtanP6 = N3.frac (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanP6_exact : (q11EdgeS000G005082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P00AtanP6 = N3.frac (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_93f00878fede5a42
  have hBridge2 : q11EdgeS000G005082P00AtanP5 = N3.frac (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12cd55336c6ae6c7
  have hBridge3 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1231409783 : Int) * (1231409783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1516370053668107089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P00AtanDown ^ 2) = (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanDown) := pow_two q11EdgeS000G005082P00AtanDown
  have hBridge10 : (q11EdgeS000G005082P00AtanDown ^ 2) = N3.frac (1516370053668107089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8017260506483223005011192659728039720490338043267649667699889118039079235300934333432994449 : Int) * (1516370053668107089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P00AtanP5 * (q11EdgeS000G005082P00AtanDown ^ 2)) = N3.frac (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P00AtanP5 * (q11EdgeS000G005082P00AtanDown ^ 2)) = q11EdgeS000G005082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P00AtanDown ^ 2) 5 q11EdgeS000G005082P00AtanP5 q11EdgeS000G005082P00AtanP6 q11EdgeS000G005082P00AtanP5_exact hBridge19
def q11EdgeS000G005082P00AtanSeries : QI := ⟨((10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Rat) / (45045 * 2 ^ 494)), ((10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G005082P00AtanShifted : QI := ⟨((10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Rat) / (45045 * 2 ^ 494)), ((10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G005082P00AtanPositive : QI := ⟨((68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G005082P00AtanValue : QI := ⟨((430545804999 : Rat) / 274877906944), ((861091609999 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f698ea05efecdf22 : q11EdgeS000G005082P00AtanSeries.lo = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_426851243952c011 : q11EdgeS000G005082P00AtanSeries.hi = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanSeries_exact : atser q11EdgeS000G005082P00AtanRatio = q11EdgeS000G005082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P00AtanRatio q11EdgeS000G005082P00AtanDown q11EdgeS000G005082P00AtanUp q11EdgeS000G005082P00AtanH0 q11EdgeS000G005082P00AtanP6 q11EdgeS000G005082P00AtanSeries
    q11EdgeS000G005082P00AtanDown_exact q11EdgeS000G005082P00AtanUp_exact q11EdgeS000G005082P00AtanH0_exact q11EdgeS000G005082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00AtanDown = N3.frac (1231409783) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G005082P00AtanUp = N3.frac (4925639133) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P00AtanH0 = N3.frac (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6e8219aa841b4443
  have hBridge7 : q11EdgeS000G005082P00AtanP6 = N3.frac (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_93f00878fede5a42
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1231409783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1231409783 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1231409783 : Int) * (8532939884715508029953826346217652800628927965171168647276844482195867893775651528177184253077391975646875743262166933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (10507545651789568759900198801015562705991810449114060341799582604745561046570942098996284846633048334937260543638428695075305539 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanH0) = N3.frac (10507545651789568759900198801015562705991810449114060341799582604745561046570942098996284846633048334937260543638428695075305539) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1231409783 : Int) * (12157133744487160290460813228240878896855107233990855622509018717373832080380343882274562741068909094874548961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) = N3.frac (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) / (13 : Rat)) = N3.frac (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((10507545651789568759900198801015562705991810449114060341799582604745561046570942098996284846633048334937260543638428695075305539 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanH0) - ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) / (13 : Rat))) = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((10507545651789568759900198801015562705991810449114060341799582604745561046570942098996284846633048334937260543638428695075305539 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14970413426200911499562566987391630154105626981450409746098160654304248891979597817537096851399550536566194748287885463 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10321060131872617839453668079364424079419883872820832858113903318849127513035480944421429531076941888465123141696184024989244936836346856508256195255247 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanH0) + ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) / (13 : Rat))) = N3.frac (10321060131872617839453668079364424079419883872820832858113903318849127513035480944421429531076941888465123141696184024989244936836346856508256195255247) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4925639133 : Int) * 274877906944 - (1231409783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G005082P00AtanUp - q11EdgeS000G005082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10321060131872617839453668079364424079419883872820832858113903318849127513035480944421429531076941888465123141696184024989244936836346856508256195255247 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanH0) + ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P00AtanUp - q11EdgeS000G005082P00AtanDown)) = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P00AtanSeries.lo = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f698ea05efecdf22
  have hBridge52 : q11EdgeS000G005082P00AtanSeries.hi = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_426851243952c011
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanH0) - ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) / (13 : Rat))) = q11EdgeS000G005082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanH0) + ((q11EdgeS000G005082P00AtanDown * q11EdgeS000G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P00AtanUp - q11EdgeS000G005082P00AtanDown)) = q11EdgeS000G005082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80847d34939d48e7 : q11EdgeS000G005082P00AtanShifted.lo = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61470c7987a842f5 : q11EdgeS000G005082P00AtanShifted.hi = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanShifted_exact : atanS q11EdgeS000G005082P00AtanReduced = q11EdgeS000G005082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P00AtanReduced q11EdgeS000G005082P00AtanRatio q11EdgeS000G005082P00AtanIndex q11EdgeS000G005082P00AtanSeries q11EdgeS000G005082P00AtanShifted
    q11EdgeS000G005082P00AtanIndex_exact q11EdgeS000G005082P00AtanRatio_exact q11EdgeS000G005082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00AtanSeries.lo = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f698ea05efecdf22
  have hBridge5 : q11EdgeS000G005082P00AtanSeries.hi = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_426851243952c011
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P00AtanSeries.lo) = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P00AtanSeries.hi) = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P00AtanShifted.lo = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80847d34939d48e7
  have hBridge17 : q11EdgeS000G005082P00AtanShifted.hi = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61470c7987a842f5
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P00AtanSeries.lo) = q11EdgeS000G005082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P00AtanSeries.hi) = q11EdgeS000G005082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e9ca731739dc579d : q11EdgeS000G005082P00AtanPositive.lo = N3.frac (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddc47e31b501461d : q11EdgeS000G005082P00AtanPositive.hi = N3.frac (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P00AtanPositive_exact : atanP q11EdgeS000G005082P00AtanMagnitude = q11EdgeS000G005082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P00AtanMagnitude q11EdgeS000G005082P00AtanReduced q11EdgeS000G005082P00AtanShifted q11EdgeS000G005082P00AtanPositive
    q11EdgeS000G005082P00AtanReduced_exact q11EdgeS000G005082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00AtanMagnitude = N3.frac (168468193612382256519) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (168468193612382256519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167713482606132256518 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P00AtanShifted.lo = N3.frac (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80847d34939d48e7
  have hBridge24 : q11EdgeS000G005082P00AtanShifted.hi = N3.frac (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61470c7987a842f5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (10321060133968006660950987271991258698704054384818258464012158808473429978449362335337782136275551544746817849579995083277517575877375088851356814744527 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P00AtanShifted.hi) = N3.frac (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (10321060131872617839453668079260679114376311556128864268891279321881175518054029604880969277742613443643704528820651943809046051617943126902621148996657 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P00AtanShifted.lo) = N3.frac (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P00AtanPositive.lo = N3.frac (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9ca731739dc579d
  have hBridge46 : q11EdgeS000G005082P00AtanPositive.hi = N3.frac (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddc47e31b501461d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P00AtanShifted.hi) = q11EdgeS000G005082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P00AtanShifted.lo) = q11EdgeS000G005082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P00AtanValue_exact : atanI q11EdgeS000G005082P00AtanArgument = q11EdgeS000G005082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P00AtanArgument q11EdgeS000G005082P00AtanMagnitude q11EdgeS000G005082P00AtanPositive q11EdgeS000G005082P00AtanValue
    q11EdgeS000G005082P00AtanMagnitude_exact q11EdgeS000G005082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00AtanArgument = N3.frac (168468193612382256519) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (168468193612382256519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168468193612382256519 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P00AtanPositive.lo = N3.frac (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9ca731739dc579d
  have hBridge10 : q11EdgeS000G005082P00AtanPositive.hi = N3.frac (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddc47e31b501461d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722183219996 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12746603258075352791991636048089042936950153558130248692863047421927959761350615038931850648556159570851574000347766761889896162142960290809575320731384978296052645888 rfl
  have hInt13 : (68829411845216458104082591263427300456934353309479623149985386461908779151209073465056550926052700941563538288356486338011184641641726776476070548189431343506231664813 : Int) * 1099511627776 < ((1722183219996 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31196885319732106602565878706921324638814097484477134272902804217548562105879491948042895730348526629427927284765908653211808233005021212822249984868615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P00AtanPositive.lo) = N3.frac (1722183219996) 1099511627776 := root129_rdn_cert (1722183219996 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722183219998 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12746603499657236075873040197524403065575042191307505653190135923544496250528912344802955743713607543514318511578925308029460009925065236628173974826226466087675887615 rfl
  have hInt17 : (68829411845256424474341243780030223625495423331616823162057034550591059200734774151370861881231841171114789151155385668126589554764748308343386925117942819322730635091 : Int) * 1099511627776 ≤ (1722183219998 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31196885078150223318684474557485964510189208851299877312575715715932025616701194642171790635191078656765182773534750107072244385222916267003651330773773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G005082P00AtanPositive.hi) = N3.frac (1722183219998) 1099511627776 := root129_rup_cert (1722183219998 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P00AtanValue.lo = N3.frac (430545804999) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G005082P00AtanValue.hi = N3.frac (861091609999) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722183219996 : Int) * 274877906944 = (430545804999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P00AtanPositive.lo) = q11EdgeS000G005082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722183219998 : Int) * 549755813888 = (861091609999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P00AtanPositive.hi) = q11EdgeS000G005082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P00 : EV := ⟨⟨((-532403466143 : Rat) / 1099511627776), ((-532403466139 : Rat) / 1099511627776)⟩, ⟨((844896731693 : Rat) / 1099511627776), ((422448365847 : Rat) / 549755813888)⟩, ⟨((430545804999 : Rat) / 274877906944), ((861091609999 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G005082P00AtU_exact : edge q11EdgeS000G005082P00U q11EdgeS000G005082Y = q11EdgeS000G005082P00 := by
  refine q11Edge082_exact q11EdgeS000G005082P00U q11EdgeS000G005082Y q11EdgeS000G005082P00LogArgument q11EdgeS000G005082P00AtanArgument q11EdgeS000G005082P00LogValue q11EdgeS000G005082P00AtanValue q11EdgeS000G005082P00
    q11EdgeS000G005082P00LogArgument_exact q11EdgeS000G005082P00AtanArgument_exact q11EdgeS000G005082P00LogValue_exact q11EdgeS000G005082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P00U = N3.frac (168468193612382256519) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (168468193612382256519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168468193612382256519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P00LogValue.lo = N3.frac (844896731693) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082P00LogValue.hi = N3.frac (422448365847) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844896731693 : Int) * (1099511627776 : Int) = (844896731693 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) = N3.frac (844896731693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422448365847 : Int) * (549755813888 : Int) = (422448365847 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) = N3.frac (422448365847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P00AtanValue.lo = N3.frac (430545804999) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G005082P00AtanValue.hi = N3.frac (861091609999) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844896731693 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254614896083 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254614896083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168468193612382256519 : Int) * (-254614896083 : Int) * (85900874542326985371450081280000 : Int) = (-42894511609907432625658234315077 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) - (1 : Rat))) = N3.frac (-42894511609907432625658234315077) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268440232944771829285781504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (430545804999 : Int) * (268440232944771829285781504 : Int) = (4061720721593894628046875 : Int) * 15625278054781481 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.lo) = N3.frac (4061720721593894628046875) (268440232944771829285781504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268440232944771829285781504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42894511609907432625658234315077 : Int) * 268440232944771829285781504 + (4061720721593894628046875 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (-41594760978997386344683234315077 : Int) * 85900874542326985371450081280000 * 268440232944771829285781504 := rfl
  have hBridge57 : ((q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.lo)) = N3.frac (-41594760978997386344683234315077) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422448365847 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127307448041 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127307448041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42950437271163492685725040640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168468193612382256519 : Int) * (-127307448041 : Int) * (42950437271163492685725040640000 : Int) = (-21447255804869482216022926029279 : Int) * 78126390273907405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) - (1 : Rat))) = N3.frac (-21447255804869482216022926029279) (42950437271163492685725040640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (861091609999 : Int) * (536880465889543658571563008 : Int) = (8123441443197223143671875 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.hi) = N3.frac (8123441443197223143671875) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42950437271163492685725040640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42950437271163492685725040640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-21447255804869482216022926029279 : Int) * 536880465889543658571563008 + (8123441443197223143671875 : Int) * 42950437271163492685725040640000) * (42950437271163492685725040640000 : Int) = (-20797380489413704364529176029279 : Int) * 42950437271163492685725040640000 * 536880465889543658571563008 := rfl
  have hBridge77 : ((q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.hi)) = N3.frac (-20797380489413704364529176029279) (42950437271163492685725040640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-532403466143 : Int) * 85900874542326985371450081280000 ≤ (-41594760978997386344683234315077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78812168351862062704345374261248 rfl
  have hInt80 : (-41594760978997386344683234315077 : Int) * 1099511627776 < ((-532403466143 : Int)+1) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7088706190464922667104707018751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.lo))) = N3.frac (-532403466143) 1099511627776 := root129_rdn_cert (-532403466143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42950437271163492685725040640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-532403466139 : Int)-1) * 42950437271163492685725040640000 < (-20797380489413704364529176029279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4000954783039323931770403946495 rfl
  have hInt84 : (-20797380489413704364529176029279 : Int) * 1099511627776 ≤ (-532403466139 : Int) * 42950437271163492685725040640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38949482488124168753954636693504 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.hi))) = N3.frac (-532403466139) 1099511627776 := root129_rup_cert (-532403466139 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P00.g.lo = N3.frac (-532403466143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-532403466143 : Int) * 1099511627776 = (-532403466143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.lo))) = q11EdgeS000G005082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P00.g.hi = N3.frac (-532403466139) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-532403466139 : Int) * 1099511627776 = (-532403466139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P00AtanValue.hi))) = q11EdgeS000G005082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P00.l.lo = N3.frac (844896731693) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844896731693 : Int) * 1099511627776 = (844896731693 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.lo) = q11EdgeS000G005082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P00.l.hi = N3.frac (422448365847) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422448365847 : Int) * 549755813888 = (422448365847 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P00LogValue.hi) = q11EdgeS000G005082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P00.a.lo = N3.frac (430545804999) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430545804999 : Int) * 274877906944 = (430545804999 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G005082P00AtanValue.lo = q11EdgeS000G005082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P00.a.hi = N3.frac (861091609999) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861091609999 : Int) * 549755813888 = (861091609999 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G005082P00AtanValue.hi = q11EdgeS000G005082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P00_exact : edge (q11EdgeS000G005082X - pinnedEdge 0) q11EdgeS000G005082Y = q11EdgeS000G005082P00 := by
  rw [q11EdgeS000G005082P00U_exact]
  exact q11EdgeS000G005082P00AtU_exact

end Li2Lean.P0.Q11Data
end
