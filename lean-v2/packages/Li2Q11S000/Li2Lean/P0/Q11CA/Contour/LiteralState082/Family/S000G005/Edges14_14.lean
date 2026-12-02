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
def q11EdgeS000G005082E0U : Rat := ((187999791180859107769 : Rat) / 78126390273907405000)
def q11EdgeS000G005082E0LogArgument : Rat := ((35344491072749584842286031920998756157361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082E0AtanArgument : Rat := ((187999791180859107769 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082E0U_exact : q11EdgeS000G005082X = q11EdgeS000G005082E0U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082E0U = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187999791180859107769 : Int) * 78126390273907405000 = (187999791180859107769 : Int) * 78126390273907405000 := rfl
  have hBridge6 : q11EdgeS000G005082X = q11EdgeS000G005082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G005082E0LogArgument_exact : q11EdgeS000G005082E0U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082E0LogArgument := by
  have hBridge1 : q11EdgeS000G005082E0U = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187999791180859107769 : Int) * (187999791180859107769 : Int) * (6103732857230893568861166513834025000000 : Int) = (35343921484046629954746969420998756157361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082E0U * q11EdgeS000G005082E0U) = N3.frac (35343921484046629954746969420998756157361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0U ^ 2) = (q11EdgeS000G005082E0U * q11EdgeS000G005082E0U) := pow_two q11EdgeS000G005082E0U
  have hBridge8 : (q11EdgeS000G005082E0U ^ 2) = N3.frac (35343921484046629954746969420998756157361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35343921484046629954746969420998756157361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (35344491072749584842286031920998756157361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082E0U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (35344491072749584842286031920998756157361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082E0LogArgument = N3.frac (35344491072749584842286031920998756157361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35344491072749584842286031920998756157361 : Int) * 6103732857230893568861166513834025000000 = (35344491072749584842286031920998756157361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082E0U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082E0AtanArgument_exact : q11EdgeS000G005082E0U / q11EdgeS000G005082Y = q11EdgeS000G005082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G005082E0U = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187999791180859107769 : Int) * 15625278054781481 * (754711006250000000 : Int) = (187999791180859107769 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082E0U / q11EdgeS000G005082Y) = N3.frac (187999791180859107769) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082E0AtanArgument = N3.frac (187999791180859107769) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187999791180859107769 : Int) * 754711006250000000 = (187999791180859107769 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082E0U / q11EdgeS000G005082Y) = q11EdgeS000G005082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082E0LogK : Int := 3
def q11EdgeS000G005082E0LogDown : Rat := ((795858858449 : Rat) / 1099511627776)
def q11EdgeS000G005082E0LogUp : Rat := ((397929429225 : Rat) / 549755813888)
def q11EdgeS000G005082E0LogY : Rat := ((-303652769327 : Rat) / 1895370486225)
theorem q11EdgeS000G005082E0LogK_exact : logRed q11EdgeS000G005082E0LogArgument = q11EdgeS000G005082E0LogK := by
  have hBridge1 : q11EdgeS000G005082E0LogArgument = N3.frac (35344491072749584842286031920998756157361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2953898279104395976127293524383065316241 : Int) * 35344491072749584842286031920998756157361 + (-17104947709487584916436010519391416244777 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082E0LogArgument.num = (35344491072749584842286031920998756157361 : Int) ∧ q11EdgeS000G005082E0LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (2953898279104395976127293524383065316241) (-17104947709487584916436010519391416244777) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35344491072749584842286031920998756157361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35344491072749584842286031920998756157361 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35344491072749584842286031920998756157361 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (35344491072749584842286031920998756157361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (35344491072749584842286031920998756157361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082E0LogArgument / pow2z (2 : Int)) = N3.frac (35344491072749584842286031920998756157361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24414931428923574275444666055336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414931428923574275444666055336099999999 rfl
  have hInt41 : (4 : Int) * 24414931428923574275444666055336100000000 < (35344491072749584842286031920998756157361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8373747502554457425079431541651868472082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G005082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35344491072749584842286031920998756157361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G005082E0LogDown_exact : rdn (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK) = q11EdgeS000G005082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogArgument = N3.frac (35344491072749584842286031920998756157361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48829862857847148550889332110672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35344491072749584842286031920998756157361 : Int) * 1 * (48829862857847148550889332110672200000000 : Int) = (35344491072749584842286031920998756157361 : Int) * 6103732857230893568861166513834025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK) = N3.frac (35344491072749584842286031920998756157361) (48829862857847148550889332110672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48829862857847148550889332110672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795858858449 : Int) * 48829862857847148550889332110672200000000 ≤ (35344491072749584842286031920998756157361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45740058529622757113621796211878114459136 rfl
  have hInt18 : (35344491072749584842286031920998756157361 : Int) * 1099511627776 < ((795858858449 : Int)+1) * 48829862857847148550889332110672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3089804328224391437267535898794085540863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK)) = N3.frac (795858858449) 1099511627776 := root129_rdn_cert (795858858449 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082E0LogDown = N3.frac (795858858449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795858858449 : Int) * 1099511627776 = (795858858449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK)) = q11EdgeS000G005082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082E0LogUp_exact : rup (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK) = q11EdgeS000G005082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogArgument = N3.frac (35344491072749584842286031920998756157361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48829862857847148550889332110672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35344491072749584842286031920998756157361 : Int) * 1 * (48829862857847148550889332110672200000000 : Int) = (35344491072749584842286031920998756157361 : Int) * 6103732857230893568861166513834025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK) = N3.frac (35344491072749584842286031920998756157361) (48829862857847148550889332110672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48829862857847148550889332110672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795858858450 : Int)-1) * 48829862857847148550889332110672200000000 < (35344491072749584842286031920998756157361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45740058529622757113621796211878114459135 rfl
  have hInt18 : (35344491072749584842286031920998756157361 : Int) * 1099511627776 ≤ (795858858450 : Int) * 48829862857847148550889332110672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3089804328224391437267535898794085540864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK)) = N3.frac (795858858450) 1099511627776 := root129_rup_cert (795858858450 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082E0LogUp = N3.frac (397929429225) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795858858450 : Int) * 549755813888 = (397929429225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082E0LogArgument / pow2z q11EdgeS000G005082E0LogK)) = q11EdgeS000G005082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082E0LogY_exact : logCoordinate q11EdgeS000G005082E0LogDown = q11EdgeS000G005082E0LogY := by
  have hBridge1 : q11EdgeS000G005082E0LogDown = N3.frac (795858858449) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795858858449 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303652769327 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082E0LogDown - (1 : Rat)) = N3.frac (-303652769327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795858858449 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895370486225 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082E0LogDown + (1 : Rat)) = N3.frac (1895370486225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303652769327 : Int) * 1099511627776 * (1895370486225 : Int) = (-303652769327 : Int) * 1099511627776 * (1895370486225 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082E0LogDown - (1 : Rat)) / (q11EdgeS000G005082E0LogDown + (1 : Rat))) = N3.frac (-303652769327) (1895370486225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082E0LogDown = ((q11EdgeS000G005082E0LogDown - (1 : Rat)) / (q11EdgeS000G005082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082E0LogDown = N3.frac (-303652769327) (1895370486225) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt23 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303652769327 : Int) * 1895370486225 = (-303652769327 : Int) * 1895370486225 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082E0LogDown = q11EdgeS000G005082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082E0LogH0 : Rat := ((5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852 : Rat) / 5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125)
def q11EdgeS000G005082E0LogH1 : Rat := ((482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863 : Rat) / 1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125)
def q11EdgeS000G005082E0LogH2 : Rat := ((80815027851386305701737604867785942429740316975450269287937946281784661472 : Rat) / 396654967984286292219311137658181077184643497446823170982212430872314453125)
def q11EdgeS000G005082E0LogH3 : Rat := ((16094942627835788783102970887964813130262089478143 : Rat) / 110414134019767595328902748323387304491150801953125)
def q11EdgeS000G005082E0LogH4 : Rat := ((498105766906917635932756 : Rat) / 4390746897842302451361875)
def q11EdgeS000G005082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082E0LogP1 : Rat := ((92205004319956272032929 : Rat) / 3592429280052792914750625)
def q11EdgeS000G005082E0LogP2 : Rat := ((8501762821643154787614629166641664162460319041 : Rat) / 12905548132180628025456165388447866758705937890625)
def q11EdgeS000G005082E0LogP3 : Rat := ((783905077696850711885725300886727275488806116141830551494630997701089 : Rat) / 46362268985176319869789613492514671359244045156122188816102751660400390625)
def q11EdgeS000G005082E0LogP4 : Rat := ((72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681 : Rat) / 166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625)
def q11EdgeS000G005082E0LogP5 : Rat := ((6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649 : Rat) / 598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625)
def q11EdgeS000G005082E0LogP6 : Rat := ((614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921 : Rat) / 2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625)
theorem q11EdgeS000G005082E0LogH6_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 6 0 = q11EdgeS000G005082E0LogH6 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082E0LogH5_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 5 1 = q11EdgeS000G005082E0LogH5 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92205004319956272032929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592429280052792914750625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH6)) = q11EdgeS000G005082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 5 0 q11EdgeS000G005082E0LogH6 q11EdgeS000G005082E0LogH5 q11EdgeS000G005082E0LogH6_exact hBridge32
theorem q11EdgeS000G005082E0LogH4_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 4 2 = q11EdgeS000G005082E0LogH4 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH4 = N3.frac (498105766906917635932756) (4390746897842302451361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39516722080580722062256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92205004319956272032929 : Int) * (1 : Int) * (39516722080580722062256875 : Int) = (92205004319956272032929 : Int) * 3592429280052792914750625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH5) = N3.frac (92205004319956272032929) (39516722080580722062256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39516722080580722062256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4390746897842302451361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39516722080580722062256875 + (92205004319956272032929 : Int) * 9) * (4390746897842302451361875 : Int) = (498105766906917635932756 : Int) * 9 * 39516722080580722062256875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH5)) = N3.frac (498105766906917635932756) (4390746897842302451361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4390746897842302451361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4390746897842302451361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (498105766906917635932756 : Int) * 4390746897842302451361875 = (498105766906917635932756 : Int) * 4390746897842302451361875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH5)) = q11EdgeS000G005082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 4 1 q11EdgeS000G005082E0LogH5 q11EdgeS000G005082E0LogH4 q11EdgeS000G005082E0LogH5_exact hBridge32
theorem q11EdgeS000G005082E0LogH3_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 3 3 = q11EdgeS000G005082E0LogH3 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH3 = N3.frac (16094942627835788783102970887964813130262089478143) (110414134019767595328902748323387304491150801953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E0LogH4 = N3.frac (498105766906917635932756) (4390746897842302451361875) := rfl
  have hInt19 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4390746897842302451361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15773447717109656475557535474769614927307257421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92205004319956272032929 : Int) * (498105766906917635932756 : Int) * (15773447717109656475557535474769614927307257421875 : Int) = (45927844389447472506490773313599743279261722324 : Int) * 3592429280052792914750625 * 4390746897842302451361875 := rfl
  have hBridge23 : ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH4) = N3.frac (45927844389447472506490773313599743279261722324) (15773447717109656475557535474769614927307257421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15773447717109656475557535474769614927307257421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110414134019767595328902748323387304491150801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15773447717109656475557535474769614927307257421875 + (45927844389447472506490773313599743279261722324 : Int) * 7) * (110414134019767595328902748323387304491150801953125 : Int) = (16094942627835788783102970887964813130262089478143 : Int) * 7 * 15773447717109656475557535474769614927307257421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH4)) = N3.frac (16094942627835788783102970887964813130262089478143) (110414134019767595328902748323387304491150801953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110414134019767595328902748323387304491150801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110414134019767595328902748323387304491150801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16094942627835788783102970887964813130262089478143 : Int) * 110414134019767595328902748323387304491150801953125 = (16094942627835788783102970887964813130262089478143 : Int) * 110414134019767595328902748323387304491150801953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH4)) = q11EdgeS000G005082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 3 2 q11EdgeS000G005082E0LogH4 q11EdgeS000G005082E0LogH3 q11EdgeS000G005082E0LogH4_exact hBridge32
theorem q11EdgeS000G005082E0LogH2_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 2 4 = q11EdgeS000G005082E0LogH2 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH2 = N3.frac (80815027851386305701737604867785942429740316975450269287937946281784661472) (396654967984286292219311137658181077184643497446823170982212430872314453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E0LogH3 = N3.frac (16094942627835788783102970887964813130262089478143) (110414134019767595328902748323387304491150801953125) := rfl
  have hInt19 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110414134019767595328902748323387304491150801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92205004319956272032929 : Int) * (16094942627835788783102970887964813130262089478143 : Int) * (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) = (1484034254529047257875377336149726992811617486085635091495460107321770847 : Int) * 3592429280052792914750625 * 110414134019767595328902748323387304491150801953125 := rfl
  have hBridge23 : ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH3) = N3.frac (1484034254529047257875377336149726992811617486085635091495460107321770847) (396654967984286292219311137658181077184643497446823170982212430872314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 396654967984286292219311137658181077184643497446823170982212430872314453125 + (1484034254529047257875377336149726992811617486085635091495460107321770847 : Int) * 5) * (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) = (80815027851386305701737604867785942429740316975450269287937946281784661472 : Int) * 5 * 396654967984286292219311137658181077184643497446823170982212430872314453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH3)) = N3.frac (80815027851386305701737604867785942429740316975450269287937946281784661472) (396654967984286292219311137658181077184643497446823170982212430872314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80815027851386305701737604867785942429740316975450269287937946281784661472 : Int) * 396654967984286292219311137658181077184643497446823170982212430872314453125 = (80815027851386305701737604867785942429740316975450269287937946281784661472 : Int) * 396654967984286292219311137658181077184643497446823170982212430872314453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH3)) = q11EdgeS000G005082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 2 3 q11EdgeS000G005082E0LogH3 q11EdgeS000G005082E0LogH2 q11EdgeS000G005082E0LogH3_exact hBridge32
theorem q11EdgeS000G005082E0LogH1_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 1 5 = q11EdgeS000G005082E0LogH1 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH1 = N3.frac (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863) (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E0LogH2 = N3.frac (80815027851386305701737604867785942429740316975450269287937946281784661472) (396654967984286292219311137658181077184643497446823170982212430872314453125) := rfl
  have hInt19 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396654967984286292219311137658181077184643497446823170982212430872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92205004319956272032929 : Int) * (80815027851386305701737604867785942429740316975450269287937946281784661472 : Int) * (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) = (7451549992154460758340829120083229929036336270200317027327698069113061615202996312476039501611488 : Int) * 3592429280052792914750625 * 396654967984286292219311137658181077184643497446823170982212430872314453125 := rfl
  have hBridge23 : ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH2) = N3.frac (7451549992154460758340829120083229929036336270200317027327698069113061615202996312476039501611488) (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 + (7451549992154460758340829120083229929036336270200317027327698069113061615202996312476039501611488 : Int) * 3) * (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) = (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863 : Int) * 3 * 1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH2)) = N3.frac (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863) (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863 : Int) * 1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 = (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863 : Int) * 1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH2)) = q11EdgeS000G005082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 1 4 q11EdgeS000G005082E0LogH2 q11EdgeS000G005082E0LogH1 q11EdgeS000G005082E0LogH2_exact hBridge32
theorem q11EdgeS000G005082E0LogH0_exact : hsum (q11EdgeS000G005082E0LogY ^ 2) 0 6 = q11EdgeS000G005082E0LogH0 := by
  have hBridge1 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt2 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge6 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge8 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E0LogH0 = N3.frac (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852) (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E0LogH1 = N3.frac (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863) (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125) := rfl
  have hInt19 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92205004319956272032929 : Int) * (482436523680538870085506104877775961044637737703027390281340590187636815576780912255248103710595863 : Int) * (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) = (44483061750068772847740658854207071002204509458038392100213933216743168664094666617805843569704020748263136031188947172727 : Int) * 3592429280052792914750625 * 1424954921065153227981495827273078193346804204298481219762038676355571261884733747828316192626953125 := rfl
  have hBridge23 : ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH1) = N3.frac (44483061750068772847740658854207071002204509458038392100213933216743168664094666617805843569704020748263136031188947172727) (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 + (44483061750068772847740658854207071002204509458038392100213933216743168664094666617805843569704020748263136031188947172727 : Int) * 1) * (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) = (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852 : Int) * 1 * 5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH1)) = N3.frac (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852) (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852 : Int) * 5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 = (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852 : Int) * 5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082E0LogY ^ 2) * q11EdgeS000G005082E0LogH1)) = q11EdgeS000G005082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 0 5 q11EdgeS000G005082E0LogH1 q11EdgeS000G005082E0LogH0 q11EdgeS000G005082E0LogH1_exact hBridge32
theorem q11EdgeS000G005082E0LogP0_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082E0LogP0 := by
  have hBridge1 : q11EdgeS000G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082E0LogP1_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082E0LogP1 := by
  have hBridge1 : q11EdgeS000G005082E0LogP1 = N3.frac (92205004319956272032929) (3592429280052792914750625) := rfl
  have hBridge2 : q11EdgeS000G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt4 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge8 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge10 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92205004319956272032929 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1 * 3592429280052792914750625 := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogP0 * (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92205004319956272032929 : Int) * 3592429280052792914750625 = (92205004319956272032929 : Int) * 3592429280052792914750625 := rfl
  have hBridge19 : (q11EdgeS000G005082E0LogP0 * (q11EdgeS000G005082E0LogY ^ 2)) = q11EdgeS000G005082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 0 q11EdgeS000G005082E0LogP0 q11EdgeS000G005082E0LogP1 q11EdgeS000G005082E0LogP0_exact hBridge19
theorem q11EdgeS000G005082E0LogP2_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082E0LogP2 := by
  have hBridge1 : q11EdgeS000G005082E0LogP2 = N3.frac (8501762821643154787614629166641664162460319041) (12905548132180628025456165388447866758705937890625) := rfl
  have hBridge2 : q11EdgeS000G005082E0LogP1 = N3.frac (92205004319956272032929) (3592429280052792914750625) := rfl
  have hBridge3 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt4 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge8 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge10 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge9.trans hBridge8
  have hInt11 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12905548132180628025456165388447866758705937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92205004319956272032929 : Int) * (92205004319956272032929 : Int) * (12905548132180628025456165388447866758705937890625 : Int) = (8501762821643154787614629166641664162460319041 : Int) * 3592429280052792914750625 * 3592429280052792914750625 := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogP1 * (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (8501762821643154787614629166641664162460319041) (12905548132180628025456165388447866758705937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12905548132180628025456165388447866758705937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12905548132180628025456165388447866758705937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8501762821643154787614629166641664162460319041 : Int) * 12905548132180628025456165388447866758705937890625 = (8501762821643154787614629166641664162460319041 : Int) * 12905548132180628025456165388447866758705937890625 := rfl
  have hBridge19 : (q11EdgeS000G005082E0LogP1 * (q11EdgeS000G005082E0LogY ^ 2)) = q11EdgeS000G005082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 1 q11EdgeS000G005082E0LogP1 q11EdgeS000G005082E0LogP2 q11EdgeS000G005082E0LogP1_exact hBridge19
theorem q11EdgeS000G005082E0LogP3_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082E0LogP3 := by
  have hBridge1 : q11EdgeS000G005082E0LogP3 = N3.frac (783905077696850711885725300886727275488806116141830551494630997701089) (46362268985176319869789613492514671359244045156122188816102751660400390625) := rfl
  have hBridge2 : q11EdgeS000G005082E0LogP2 = N3.frac (8501762821643154787614629166641664162460319041) (12905548132180628025456165388447866758705937890625) := rfl
  have hBridge3 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt4 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge8 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge10 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge9.trans hBridge8
  have hInt11 : (12905548132180628025456165388447866758705937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46362268985176319869789613492514671359244045156122188816102751660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8501762821643154787614629166641664162460319041 : Int) * (92205004319956272032929 : Int) * (46362268985176319869789613492514671359244045156122188816102751660400390625 : Int) = (783905077696850711885725300886727275488806116141830551494630997701089 : Int) * 12905548132180628025456165388447866758705937890625 * 3592429280052792914750625 := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogP2 * (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (783905077696850711885725300886727275488806116141830551494630997701089) (46362268985176319869789613492514671359244045156122188816102751660400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46362268985176319869789613492514671359244045156122188816102751660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46362268985176319869789613492514671359244045156122188816102751660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783905077696850711885725300886727275488806116141830551494630997701089 : Int) * 46362268985176319869789613492514671359244045156122188816102751660400390625 = (783905077696850711885725300886727275488806116141830551494630997701089 : Int) * 46362268985176319869789613492514671359244045156122188816102751660400390625 := rfl
  have hBridge19 : (q11EdgeS000G005082E0LogP2 * (q11EdgeS000G005082E0LogY ^ 2)) = q11EdgeS000G005082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 2 q11EdgeS000G005082E0LogP2 q11EdgeS000G005082E0LogP3 q11EdgeS000G005082E0LogP2_exact hBridge19
theorem q11EdgeS000G005082E0LogP4_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082E0LogP4 := by
  have hBridge1 : q11EdgeS000G005082E0LogP4 = N3.frac (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681) (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625) := rfl
  have hBridge2 : q11EdgeS000G005082E0LogP3 = N3.frac (783905077696850711885725300886727275488806116141830551494630997701089) (46362268985176319869789613492514671359244045156122188816102751660400390625) := rfl
  have hBridge3 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt4 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge8 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge10 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge9.trans hBridge8
  have hInt11 : (46362268985176319869789613492514671359244045156122188816102751660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783905077696850711885725300886727275488806116141830551494630997701089 : Int) * (92205004319956272032929 : Int) * (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 : Int) = (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681 : Int) * 46362268985176319869789613492514671359244045156122188816102751660400390625 * 3592429280052792914750625 := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogP3 * (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681) (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681 : Int) * 166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 = (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681 : Int) * 166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 := rfl
  have hBridge19 : (q11EdgeS000G005082E0LogP3 * (q11EdgeS000G005082E0LogY ^ 2)) = q11EdgeS000G005082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 3 q11EdgeS000G005082E0LogP3 q11EdgeS000G005082E0LogP4 q11EdgeS000G005082E0LogP3_exact hBridge19
theorem q11EdgeS000G005082E0LogP5_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082E0LogP5 := by
  have hBridge1 : q11EdgeS000G005082E0LogP5 = N3.frac (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649) (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625) := rfl
  have hBridge2 : q11EdgeS000G005082E0LogP4 = N3.frac (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681) (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625) := rfl
  have hBridge3 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt4 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge8 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge10 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge9.trans hBridge8
  have hInt11 : (166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72279971075473776964394059130144246362835071673096375673994680231913402319603710903507159681 : Int) * (92205004319956272032929 : Int) * (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 : Int) = (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649 : Int) * 166553172592030896777057953837113035585990101801121181530627897236365472168345502992920074462890625 * 3592429280052792914750625 := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogP4 * (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649) (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649 : Int) * 598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 = (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649 : Int) * 598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 := rfl
  have hBridge19 : (q11EdgeS000G005082E0LogP4 * (q11EdgeS000G005082E0LogY ^ 2)) = q11EdgeS000G005082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 4 q11EdgeS000G005082E0LogP4 q11EdgeS000G005082E0LogP5 q11EdgeS000G005082E0LogP4_exact hBridge19
theorem q11EdgeS000G005082E0LogP6_exact : (q11EdgeS000G005082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082E0LogP6 := by
  have hBridge1 : q11EdgeS000G005082E0LogP6 = N3.frac (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921) (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625) := rfl
  have hBridge2 : q11EdgeS000G005082E0LogP5 = N3.frac (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649) (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625) := rfl
  have hBridge3 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hInt4 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge8 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge10 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge9.trans hBridge8
  have hInt11 : (598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6664575045260373994853589558502462656351241096556926783264697319248511977936747900645953555449376857183056493135649 : Int) * (92205004319956272032929 : Int) * (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 : Int) = (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921 : Int) * 598330493905298115688657845017120509332010604595481556744794530621341816829817319515893398408424869971553611850738525390625 * 3592429280052792914750625 := rfl
  have hBridge15 : (q11EdgeS000G005082E0LogP5 * (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921) (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921 : Int) * 2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 = (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921 : Int) * 2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 := rfl
  have hBridge19 : (q11EdgeS000G005082E0LogP5 * (q11EdgeS000G005082E0LogY ^ 2)) = q11EdgeS000G005082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0LogY ^ 2) 5 q11EdgeS000G005082E0LogP5 q11EdgeS000G005082E0LogP6 q11EdgeS000G005082E0LogP5_exact hBridge19
def q11EdgeS000G005082E0LogPositive : QI := ⟨((1931008514215 : Rat) / 1099511627776), ((1931008514425 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082E0LogPositive_exact : logPos q11EdgeS000G005082E0LogArgument q11EdgeS000G005082E0LogK = q11EdgeS000G005082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082E0LogArgument q11EdgeS000G005082E0LogK q11EdgeS000G005082E0LogDown q11EdgeS000G005082E0LogUp q11EdgeS000G005082E0LogY q11EdgeS000G005082E0LogH0 q11EdgeS000G005082E0LogP6 q11EdgeS000G005082E0LogPositive
    q11EdgeS000G005082E0LogDown_exact q11EdgeS000G005082E0LogUp_exact q11EdgeS000G005082E0LogY_exact q11EdgeS000G005082E0LogH0_exact q11EdgeS000G005082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0LogDown = N3.frac (795858858449) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082E0LogUp = N3.frac (397929429225) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082E0LogY = N3.frac (-303652769327) (1895370486225) := rfl
  have hBridge7 : q11EdgeS000G005082E0LogH0 = N3.frac (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852) (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125) := rfl
  have hBridge8 : q11EdgeS000G005082E0LogP6 = N3.frac (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921) (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795858858449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795858858448 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895370486225 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895370486224 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303652769327 : Int) * 1 < (0 : Int) * 1895370486225 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303652769326 rfl
  have hBridge16 : q11EdgeS000G005082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082E0LogY) = N3.frac (303652769327) (1895370486225) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303652769327) (1895370486225))
  have hInt18 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303652769327 : Int) * (5163532842939841540406257777334015873064961904330491710916789361866000934874753955809338252175116797171555148531951886625852 : Int) * (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) = (-1567921047269600223806913742728105650934351389621709441867501407790144312161490012579253739880248096820817281563032008918662293710841604 : Int) * 1895370486225 * 5119049781189772767558517118479808802062757394872453318816575428649257766210659289191532408605412776423292012500762939453125 := rfl
  have hBridge22 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0) = N3.frac (-1567921047269600223806913742728105650934351389621709441867501407790144312161490012579253739880248096820817281563032008918662293710841604) (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1567921047269600223806913742728105650934351389621709441867501407790144312161490012579253739880248096820817281563032008918662293710841604 : Int) * (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) = (-3135842094539200447613827485456211301868702779243418883735002815580288624322980025158507479760496193641634563126064017837324587421683208 : Int) * 1 * 9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) = N3.frac (-3135842094539200447613827485456211301868702779243418883735002815580288624322980025158507479760496193641634563126064017837324587421683208) (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4074023017750830144834948939162472352913030746251790156698175377871593527835358598882404874200520901605416235744938102546969701611352280613555014133453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303652769327 : Int) * (614507170838905551402169529040558359471824515630283636917164896798945909440976703959574111180008878021169661256558196226852711602991785921 : Int) * (4074023017750830144834948939162472352913030746251790156698175377871593527835358598882404874200520901605416235744938102546969701611352280613555014133453369140625 : Int) = (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * 1895370486225 * 2149459985453842108686203560894783581489041103712087615762819082076262336802156775328155869443925608842963155518541398536527537202894687652587890625 := rfl
  have hBridge32 : ((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) = N3.frac (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167) (4074023017750830144834948939162472352913030746251790156698175377871593527835358598882404874200520901605416235744938102546969701611352280613555014133453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895370486225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303652769327 : Int) * (-303652769327 : Int) * (3592429280052792914750625 : Int) = (92205004319956272032929 : Int) * 1895370486225 * 1895370486225 := rfl
  have hBridge37 : (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) = N3.frac (92205004319956272032929) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082E0LogY ^ 2) = (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogY) := pow_two q11EdgeS000G005082E0LogY
  have hBridge39 : (q11EdgeS000G005082E0LogY ^ 2) = N3.frac (92205004319956272032929) (3592429280052792914750625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592429280052792914750625 - (92205004319956272032929 : Int) * 1) * (3592429280052792914750625 : Int) = (3500224275732836642717696 : Int) * 1 * 3592429280052792914750625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2)) = N3.frac (3500224275732836642717696) (3592429280052792914750625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4074023017750830144834948939162472352913030746251790156698175377871593527835358598882404874200520901605416235744938102546969701611352280613555014133453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592429280052792914750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3969457198727721568269118884666903892624799586470065259952995900529332075380242036301154354213255561957771671134278941034898720215279861760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500224275732836642717696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * 3592429280052792914750625 * (3969457198727721568269118884666903892624799586470065259952995900529332075380242036301154354213255561957771671134278941034898720215279861760000000000000000000000 : Int) = (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * 4074023017750830144834948939162472352913030746251790156698175377871593527835358598882404874200520901605416235744938102546969701611352280613555014133453369140625 * (3500224275732836642717696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))) = N3.frac (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167) (3969457198727721568269118884666903892624799586470065259952995900529332075380242036301154354213255561957771671134278941034898720215279861760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3969457198727721568269118884666903892624799586470065259952995900529332075380242036301154354213255561957771671134278941034898720215279861760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * (1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 : Int) = (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * 1 * 3969457198727721568269118884666903892624799586470065259952995900529332075380242036301154354213255561957771671134278941034898720215279861760000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2)))) = N3.frac (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167) (1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G005082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G005082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397929429225 : Int) * 1099511627776 - (795858858449 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G005082E0LogUp - q11EdgeS000G005082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795858858449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795858858449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795858858449 : Int) = (1 : Int) * 1099511627776 * (795858858449 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082E0LogUp - q11EdgeS000G005082E0LogDown) / q11EdgeS000G005082E0LogDown) = N3.frac (1) (795858858449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3135842094539200447613827485456211301868702779243418883735002815580288624322980025158507479760496193641634563126064017837324587421683208 : Int) * 1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 - (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * 9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125) * (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 : Int) = (-9878535564627503689261965234926160421291040016558387284374683742278009990039303708991212881096058223704433643994502310269187654828877834505304126578945659259463 : Int) * 9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 * 1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) = N3.frac (-9878535564627503689261965234926160421291040016558387284374683742278009990039303708991212881096058223704433643994502310269187654828877834505304126578945659259463) (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9878535564627503689261965234926160421291040016558387284374683742278009990039303708991212881096058223704433643994502310269187654828877834505304126578945659259463 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000) * (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 : Int) = (53679221751922117025252174710145164688866838567225823295411463031010279862155842209722969460725908045995969719623824047765585402424187431658818209027899841820089 : Int) * 30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogK : Rat) * L2.lo)) = N3.frac (53679221751922117025252174710145164688866838567225823295411463031010279862155842209722969460725908045995969719623824047765585402424187431658818209027899841820089) (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3135842094539200447613827485456211301868702779243418883735002815580288624322980025158507479760496193641634563126064017837324587421683208 : Int) * 1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 + (186596804196533568477062725409100895155979475200506023216390493814512082936231130609017325115304287611574311372268394924823708199587721173345179245167 : Int) * 9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125) * (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) = (-49392677794401610600043656629163142393453662228771097240995491136065913902761657772776470291691623050765307927790067600016605455721538109790011572199570692541597 : Int) * 9702495872783639469444650496993061142010723266483616168743987511788331487328054672732767668451286588216242198148729830734729766845703125 * 1984728599363860784134559442333451946312399793235032629976497950264666037690121018150577177106627780978885835567139470517449360107639930880000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) = N3.frac (-49392677794401610600043656629163142393453662228771097240995491136065913902761657772776470291691623050765307927790067600016605455721538109790011572199570692541597) (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795858858449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49392677794401610600043656629163142393453662228771097240995491136065913902761657772776470291691623050765307927790067600016605455721538109790011572199570692541597 : Int) * 795858858449 + (1 : Int) * 152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000) * (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) = (-49392677794209586473493319926675551437165345763877769771940678556593965003516668494613357690509320340620242956633787478184374790862654259550011572199570692541597 : Int) * 152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 * 795858858449 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogUp - q11EdgeS000G005082E0LogDown) / q11EdgeS000G005082E0LogDown)) = N3.frac (-49392677794209586473493319926675551437165345763877769771940678556593965003516668494613357690509320340620242956633787478184374790862654259550011572199570692541597) (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49392677794209586473493319926675551437165345763877769771940678556593965003516668494613357690509320340620242956633787478184374790862654259550011572199570692541597 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000) * (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Int) = (268396108788538517099535852105134125954759130386222310526588219662084776794983632125468691873306928963074557189369475329395613123418681288960130908019521636889443 : Int) * 152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogUp - q11EdgeS000G005082E0LogDown) / q11EdgeS000G005082E0LogDown)) + ((q11EdgeS000G005082E0LogK : Rat) * L2.hi)) = N3.frac (268396108788538517099535852105134125954759130386222310526588219662084776794983632125468691873306928963074557189369475329395613123418681288960130908019521636889443) (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1931008514215 : Int) * 30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 ≤ (53679221751922117025252174710145164688866838567225823295411463031010279862155842209722969460725908045995969719623824047765585402424187431658818209027899841820089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29300520369162222477313570523145334283335642810996098348447312649437589826379064374963408981680200940190930188194015661435698275878864001055173678298974927192064 rfl
  have hInt115 : (53679221751922117025252174710145164688866838567225823295411463031010279862155842209722969460725908045995969719623824047765585402424187431658818209027899841820089 : Int) * 1099511627776 < ((1931008514215 : Int)+1) * 30564820430203456075672215411935159973210956815819502501638068434075856980427863679518888527442067827074841867733947845968720145657654935552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1264300061041233598358644888789825689875314004823404153190755784638267154048799304555479545761866886883911679539932184533021869778790934496826321701025072807935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogK : Rat) * L2.lo))) = N3.frac (1931008514215) 1099511627776 := root129_rdn_cert (1931008514215 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1931008514425 : Int)-1) * 152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 < (268396108788538517099535852105134125954759130386222310526588219662084776794983632125468691873306928963074557189369475329395613123418681288960130908019521636889443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12862824412166913318066820909834794577341671422362361276338768058588151132071216427262470837525570545794655927079039408676092072512441032353167361163482279968767 rfl
  have hInt119 : (268396108788538517099535852105134125954759130386222310526588219662084776794983632125468691873306928963074557189369475329395613123418681288960130908019521636889443 : Int) * 1099511627776 ≤ (1931008514425 : Int) * 152824102151017280378361077059675799866054784079097512508190342170379284902139318397594442637210339135374209338669739229843600728288274677760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139961277738850367060294256149841005288713112656735151231851574111791133770068101970331971799684768589579553411590699821167508655775833645406832638836517720031232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogUp - q11EdgeS000G005082E0LogDown) / q11EdgeS000G005082E0LogDown)) + ((q11EdgeS000G005082E0LogK : Rat) * L2.hi))) = N3.frac (1931008514425) 1099511627776 := root129_rup_cert (1931008514425 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082E0LogPositive.lo = N3.frac (1931008514215) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G005082E0LogPositive.hi = N3.frac (1931008514425) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1931008514215 : Int) * 1099511627776 = (1931008514215 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogK : Rat) * L2.lo))) = q11EdgeS000G005082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1931008514425 : Int) * 1099511627776 = (1931008514425 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082E0LogY * q11EdgeS000G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082E0LogY) * q11EdgeS000G005082E0LogP6) / ((1 : Rat) - (q11EdgeS000G005082E0LogY ^ 2))))) + ((q11EdgeS000G005082E0LogUp - q11EdgeS000G005082E0LogDown) / q11EdgeS000G005082E0LogDown)) + ((q11EdgeS000G005082E0LogK : Rat) * L2.hi))) = q11EdgeS000G005082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082E0LogValue : QI := ⟨((1931008514215 : Rat) / 1099511627776), ((1931008514425 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082E0LogValue_exact : logI q11EdgeS000G005082E0LogArgument = q11EdgeS000G005082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082E0LogArgument q11EdgeS000G005082E0LogK q11EdgeS000G005082E0LogPositive q11EdgeS000G005082E0LogValue q11EdgeS000G005082E0LogK_exact q11EdgeS000G005082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0LogArgument = N3.frac (35344491072749584842286031920998756157361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (35344491072749584842286031920998756157361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35344491072749584842286031920998756157360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082E0LogPositive.lo = N3.frac (1931008514215) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082E0LogPositive.hi = N3.frac (1931008514425) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082E0LogValue.lo = N3.frac (1931008514215) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082E0LogValue.hi = N3.frac (1931008514425) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1931008514215 : Int) * 1099511627776 = (1931008514215 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082E0LogPositive.lo = q11EdgeS000G005082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1931008514425 : Int) * 1099511627776 = (1931008514425 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082E0LogPositive.hi = q11EdgeS000G005082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082E0AtanMagnitude : Rat := ((187999791180859107769 : Rat) / 754711006250000000)
def q11EdgeS000G005082E0AtanReduced : Rat := ((754711006250000000 : Rat) / 187999791180859107769)
def q11EdgeS000G005082E0AtanRatio : Rat := ((754711006250000000 : Rat) / 187999791180859107769)
def q11EdgeS000G005082E0AtanDown : Rat := ((4413906641 : Rat) / 1099511627776)
def q11EdgeS000G005082E0AtanUp : Rat := ((2206953321 : Rat) / 549755813888)
def q11EdgeS000G005082E0AtanIndex : Nat := 0
theorem q11EdgeS000G005082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082E0AtanArgument = q11EdgeS000G005082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082E0AtanArgument = N3.frac (187999791180859107769) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (187999791180859107769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187999791180859107769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082E0AtanMagnitude = N3.frac (187999791180859107769) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187999791180859107769 : Int) * 754711006250000000 = (187999791180859107769 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082E0AtanArgument = q11EdgeS000G005082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082E0AtanMagnitude = q11EdgeS000G005082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G005082E0AtanMagnitude = N3.frac (187999791180859107769) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (187999791180859107769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187245080174609107768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (187999791180859107769 : Int) = (754711006250000000 : Int) * 1 * (187999791180859107769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082E0AtanMagnitude) = N3.frac (754711006250000000) (187999791180859107769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082E0AtanReduced = N3.frac (754711006250000000) (187999791180859107769) := rfl
  have hInt14 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 187999791180859107769 = (754711006250000000 : Int) * 187999791180859107769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082E0AtanMagnitude) = q11EdgeS000G005082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082E0AtanIndex_exact : atIdx q11EdgeS000G005082E0AtanReduced = q11EdgeS000G005082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G005082E0AtanReduced = N3.frac (754711006250000000) (187999791180859107769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187999791180859107769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187999791180859107768 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 187999791180859107769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181962103130859107768 rfl
  have hBridge13 : q11EdgeS000G005082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082E0AtanIndex]
theorem q11EdgeS000G005082E0AtanRatio_exact : (q11EdgeS000G005082E0AtanReduced - (q11EdgeS000G005082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082E0AtanReduced * ((q11EdgeS000G005082E0AtanIndex : Rat) / 4)) = q11EdgeS000G005082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G005082E0AtanReduced = N3.frac (754711006250000000) (187999791180859107769) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 187999791180859107769) * (187999791180859107769 : Int) = (754711006250000000 : Int) * 187999791180859107769 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082E0AtanReduced - ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (187999791180859107769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187999791180859107769 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082E0AtanReduced * ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082E0AtanReduced * ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (187999791180859107769 : Int) = (754711006250000000 : Int) * 187999791180859107769 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082E0AtanReduced - ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082E0AtanReduced * ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (187999791180859107769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082E0AtanRatio = N3.frac (754711006250000000) (187999791180859107769) := rfl
  have hInt35 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187999791180859107769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 187999791180859107769 = (754711006250000000 : Int) * 187999791180859107769 := rfl
  have hBridge38 : ((q11EdgeS000G005082E0AtanReduced - ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082E0AtanReduced * ((q11EdgeS000G005082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082E0AtanDown_exact : rdn q11EdgeS000G005082E0AtanRatio = q11EdgeS000G005082E0AtanDown := by
  have hBridge1 : q11EdgeS000G005082E0AtanRatio = N3.frac (754711006250000000) (187999791180859107769) := rfl
  have hInt2 : 0 < (187999791180859107769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4413906641 : Int) * 187999791180859107769 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182593161733076206071 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((4413906641 : Int)+1) * 187999791180859107769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5406629447782901697 rfl
  have hBridge5 : (rdn q11EdgeS000G005082E0AtanRatio) = N3.frac (4413906641) 1099511627776 := root129_rdn_cert (4413906641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4413906641 : Int) * 1099511627776 = (4413906641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082E0AtanRatio) = q11EdgeS000G005082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082E0AtanUp_exact : rup q11EdgeS000G005082E0AtanRatio = q11EdgeS000G005082E0AtanUp := by
  have hBridge1 : q11EdgeS000G005082E0AtanRatio = N3.frac (754711006250000000) (187999791180859107769) := rfl
  have hInt2 : 0 < (187999791180859107769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4413906642 : Int)-1) * 187999791180859107769 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182593161733076206070 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (4413906642 : Int) * 187999791180859107769 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5406629447782901698 rfl
  have hBridge5 : (rup q11EdgeS000G005082E0AtanRatio) = N3.frac (4413906642) 1099511627776 := root129_rup_cert (4413906642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082E0AtanUp = N3.frac (2206953321) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4413906642 : Int) * 549755813888 = (2206953321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082E0AtanRatio) = q11EdgeS000G005082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082E0AtanH0 : Rat := ((8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G005082E0AtanH1 : Rat := ((2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G005082E0AtanH2 : Rat := ((1224410921531818713475460407373141264018049626399888602735152354899894355493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G005082E0AtanH3 : Rat := ((144686848539894759077718063400664769925408461299455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G005082E0AtanH4 : Rat := ((13298008672614401746642007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082E0AtanP1 : Rat := ((19482571835463902881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082E0AtanP2 : Rat := ((379570605324011309632307119153000100161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082E0AtanP3 : Rat := ((7395011584855567687616573670695239130400764591692976463841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082E0AtanP4 : Rat := ((144073844426036362752937610295065467299720095202159707600435722967276032225921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082E0AtanP5 : Rat := ((2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082E0AtanP6 : Rat := ((54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082E0AtanH6_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 6 0 = q11EdgeS000G005082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082E0AtanH5_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 5 1 = q11EdgeS000G005082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19482571835463902881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH6)) = q11EdgeS000G005082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E0AtanDown ^ 2) 5 0 q11EdgeS000G005082E0AtanH6 q11EdgeS000G005082E0AtanH5 q11EdgeS000G005082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e714ad9b4b851bbc : q11EdgeS000G005082E0AtanH4 = N3.frac (13298008672614401746642007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanH4_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 4 2 = q11EdgeS000G005082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH4 = N3.frac (13298008672614401746642007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e714ad9b4b851bbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19482571835463902881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19482571835463902881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH5) = N3.frac (-19482571835463902881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19482571835463902881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298008672614401746642007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH5)) = N3.frac (13298008672614401746642007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298008672614401746642007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298008672614401746642007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH5)) = q11EdgeS000G005082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E0AtanDown ^ 2) 4 1 q11EdgeS000G005082E0AtanH5 q11EdgeS000G005082E0AtanH4 q11EdgeS000G005082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7e7695ab1b593ef : q11EdgeS000G005082E0AtanH3 = N3.frac (144686848539894759077718063400664769925408461299455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanH3_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 3 3 = q11EdgeS000G005082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH3 = N3.frac (144686848539894759077718063400664769925408461299455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7e7695ab1b593ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E0AtanH4 = N3.frac (13298008672614401746642007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e714ad9b4b851bbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19482571835463902881 : Int) * (13298008672614401746642007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-259079409232832063819291178178431504122922167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH4) = N3.frac (-259079409232832063819291178178431504122922167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-259079409232832063819291178178431504122922167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686848539894759077718063400664769925408461299455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH4)) = N3.frac (144686848539894759077718063400664769925408461299455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686848539894759077718063400664769925408461299455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686848539894759077718063400664769925408461299455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH4)) = q11EdgeS000G005082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E0AtanDown ^ 2) 3 2 q11EdgeS000G005082E0AtanH4 q11EdgeS000G005082E0AtanH3 q11EdgeS000G005082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f085f60ba66de5b6 : q11EdgeS000G005082E0AtanH2 = N3.frac (1224410921531818713475460407373141264018049626399888602735152354899894355493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanH2_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 2 4 = q11EdgeS000G005082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH2 = N3.frac (1224410921531818713475460407373141264018049626399888602735152354899894355493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f085f60ba66de5b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E0AtanH3 = N3.frac (144686848539894759077718063400664769925408461299455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7e7695ab1b593ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19482571835463902881 : Int) * (144686848539894759077718063400664769925408461299455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2818871920325385152952128340253490079342826983067048624148519178229855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH3) = N3.frac (-2818871920325385152952128340253490079342826983067048624148519178229855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2818871920325385152952128340253490079342826983067048624148519178229855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224410921531818713475460407373141264018049626399888602735152354899894355493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH3)) = N3.frac (1224410921531818713475460407373141264018049626399888602735152354899894355493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224410921531818713475460407373141264018049626399888602735152354899894355493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224410921531818713475460407373141264018049626399888602735152354899894355493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH3)) = q11EdgeS000G005082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E0AtanDown ^ 2) 2 3 q11EdgeS000G005082E0AtanH3 q11EdgeS000G005082E0AtanH2 q11EdgeS000G005082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1eeaf22ccad79e5 : q11EdgeS000G005082E0AtanH1 = N3.frac (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanH1_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 1 5 = q11EdgeS000G005082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH1 = N3.frac (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1eeaf22ccad79e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E0AtanH2 = N3.frac (1224410921531818713475460407373141264018049626399888602735152354899894355493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f085f60ba66de5b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19482571835463902881 : Int) * (1224410921531818713475460407373141264018049626399888602735152354899894355493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23854673734870214077509415530696567931616186457328696996473265214894507672215394797763840875333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH2) = N3.frac (-23854673734870214077509415530696567931616186457328696996473265214894507672215394797763840875333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23854673734870214077509415530696567931616186457328696996473265214894507672215394797763840875333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH2)) = N3.frac (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH2)) = q11EdgeS000G005082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E0AtanDown ^ 2) 1 4 q11EdgeS000G005082E0AtanH2 q11EdgeS000G005082E0AtanH1 q11EdgeS000G005082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85742c17351deddd : q11EdgeS000G005082E0AtanH0 = N3.frac (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanH0_exact : hsum (-q11EdgeS000G005082E0AtanDown ^ 2) 0 6 = q11EdgeS000G005082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge8 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (-19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E0AtanH0 = N3.frac (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85742c17351deddd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E0AtanH1 = N3.frac (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1eeaf22ccad79e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19482571835463902881 : Int) * (2467041171814916274952172561210301995798192107135476620591836583769448888768967619881723446570869947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-48064306850931151158416868771819744163536753833127770550735104719469979970094181552416823873679602546979618884089617307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH1) = N3.frac (-48064306850931151158416868771819744163536753833127770550735104719469979970094181552416823873679602546979618884089617307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-48064306850931151158416868771819744163536753833127770550735104719469979970094181552416823873679602546979618884089617307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH1)) = N3.frac (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082E0AtanDown ^ 2)) * q11EdgeS000G005082E0AtanH1)) = q11EdgeS000G005082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E0AtanDown ^ 2) 0 5 q11EdgeS000G005082E0AtanH1 q11EdgeS000G005082E0AtanH0 q11EdgeS000G005082E0AtanH1_exact hBridge33
theorem q11EdgeS000G005082E0AtanP0_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_622d66fb9c9e393f : q11EdgeS000G005082E0AtanP1 = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanP1_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP1 = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_622d66fb9c9e393f
  have hBridge2 : q11EdgeS000G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge10 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19482571835463902881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0AtanP0 * (q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19482571835463902881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19482571835463902881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E0AtanP0 * (q11EdgeS000G005082E0AtanDown ^ 2)) = q11EdgeS000G005082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0AtanDown ^ 2) 0 q11EdgeS000G005082E0AtanP0 q11EdgeS000G005082E0AtanP1 q11EdgeS000G005082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ab06b9961c9b46f : q11EdgeS000G005082E0AtanP2 = N3.frac (379570605324011309632307119153000100161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanP2_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP2 = N3.frac (379570605324011309632307119153000100161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ab06b9961c9b46f
  have hBridge2 : q11EdgeS000G005082E0AtanP1 = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_622d66fb9c9e393f
  have hBridge3 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge10 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19482571835463902881 : Int) * (19482571835463902881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (379570605324011309632307119153000100161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0AtanP1 * (q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (379570605324011309632307119153000100161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379570605324011309632307119153000100161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (379570605324011309632307119153000100161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E0AtanP1 * (q11EdgeS000G005082E0AtanDown ^ 2)) = q11EdgeS000G005082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0AtanDown ^ 2) 1 q11EdgeS000G005082E0AtanP1 q11EdgeS000G005082E0AtanP2 q11EdgeS000G005082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91179042b1418300 : q11EdgeS000G005082E0AtanP3 = N3.frac (7395011584855567687616573670695239130400764591692976463841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanP3_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP3 = N3.frac (7395011584855567687616573670695239130400764591692976463841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91179042b1418300
  have hBridge2 : q11EdgeS000G005082E0AtanP2 = N3.frac (379570605324011309632307119153000100161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ab06b9961c9b46f
  have hBridge3 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge10 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379570605324011309632307119153000100161 : Int) * (19482571835463902881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7395011584855567687616573670695239130400764591692976463841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0AtanP2 * (q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (7395011584855567687616573670695239130400764591692976463841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7395011584855567687616573670695239130400764591692976463841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7395011584855567687616573670695239130400764591692976463841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E0AtanP2 * (q11EdgeS000G005082E0AtanDown ^ 2)) = q11EdgeS000G005082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0AtanDown ^ 2) 2 q11EdgeS000G005082E0AtanP2 q11EdgeS000G005082E0AtanP3 q11EdgeS000G005082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5d831ee96ce9d4f : q11EdgeS000G005082E0AtanP4 = N3.frac (144073844426036362752937610295065467299720095202159707600435722967276032225921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanP4_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP4 = N3.frac (144073844426036362752937610295065467299720095202159707600435722967276032225921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5d831ee96ce9d4f
  have hBridge2 : q11EdgeS000G005082E0AtanP3 = N3.frac (7395011584855567687616573670695239130400764591692976463841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91179042b1418300
  have hBridge3 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge10 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7395011584855567687616573670695239130400764591692976463841 : Int) * (19482571835463902881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (144073844426036362752937610295065467299720095202159707600435722967276032225921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0AtanP3 * (q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (144073844426036362752937610295065467299720095202159707600435722967276032225921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144073844426036362752937610295065467299720095202159707600435722967276032225921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (144073844426036362752937610295065467299720095202159707600435722967276032225921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E0AtanP3 * (q11EdgeS000G005082E0AtanDown ^ 2)) = q11EdgeS000G005082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0AtanDown ^ 2) 3 q11EdgeS000G005082E0AtanP3 q11EdgeS000G005082E0AtanP4 q11EdgeS000G005082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4daac5439c3a397a : q11EdgeS000G005082E0AtanP5 = N3.frac (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanP5_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP5 = N3.frac (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4daac5439c3a397a
  have hBridge2 : q11EdgeS000G005082E0AtanP4 = N3.frac (144073844426036362752937610295065467299720095202159707600435722967276032225921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5d831ee96ce9d4f
  have hBridge3 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge10 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144073844426036362752937610295065467299720095202159707600435722967276032225921 : Int) * (19482571835463902881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0AtanP4 * (q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E0AtanP4 * (q11EdgeS000G005082E0AtanDown ^ 2)) = q11EdgeS000G005082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0AtanDown ^ 2) 4 q11EdgeS000G005082E0AtanP4 q11EdgeS000G005082E0AtanP5 q11EdgeS000G005082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_171daffcfab11534 : q11EdgeS000G005082E0AtanP6 = N3.frac (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanP6_exact : (q11EdgeS000G005082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G005082E0AtanP6 = N3.frac (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_171daffcfab11534
  have hBridge2 : q11EdgeS000G005082E0AtanP5 = N3.frac (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4daac5439c3a397a
  have hBridge3 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413906641 : Int) * (4413906641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482571835463902881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E0AtanDown ^ 2) = (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanDown) := pow_two q11EdgeS000G005082E0AtanDown
  have hBridge10 : (q11EdgeS000G005082E0AtanDown ^ 2) = N3.frac (19482571835463902881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2806929023641704053162209409938697361323776360533066793125960615788074380855118051606888594778401 : Int) * (19482571835463902881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E0AtanP5 * (q11EdgeS000G005082E0AtanDown ^ 2)) = N3.frac (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E0AtanP5 * (q11EdgeS000G005082E0AtanDown ^ 2)) = q11EdgeS000G005082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E0AtanDown ^ 2) 5 q11EdgeS000G005082E0AtanP5 q11EdgeS000G005082E0AtanP6 q11EdgeS000G005082E0AtanP5_exact hBridge19
def q11EdgeS000G005082E0AtanSeries : QI := ⟨((620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Rat) / (45045 * 2 ^ 520)), ((620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G005082E0AtanShifted : QI := ⟨((620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Rat) / (45045 * 2 ^ 520)), ((620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G005082E0AtanPositive : QI := ⟨((4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G005082E0AtanValue : QI := ⟨((1722694943247 : Rat) / 1099511627776), ((1722694943249 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_266f87b07442fb30 : q11EdgeS000G005082E0AtanSeries.lo = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bccd21c9a201a19a : q11EdgeS000G005082E0AtanSeries.hi = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanSeries_exact : atser q11EdgeS000G005082E0AtanRatio = q11EdgeS000G005082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082E0AtanRatio q11EdgeS000G005082E0AtanDown q11EdgeS000G005082E0AtanUp q11EdgeS000G005082E0AtanH0 q11EdgeS000G005082E0AtanP6 q11EdgeS000G005082E0AtanSeries
    q11EdgeS000G005082E0AtanDown_exact q11EdgeS000G005082E0AtanUp_exact q11EdgeS000G005082E0AtanH0_exact q11EdgeS000G005082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0AtanDown = N3.frac (4413906641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082E0AtanUp = N3.frac (2206953321) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082E0AtanH0 = N3.frac (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85742c17351deddd
  have hBridge7 : q11EdgeS000G005082E0AtanP6 = N3.frac (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_171daffcfab11534
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4413906641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4413906641 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4413906641 : Int) * (8947447763264287332006601514121664324808267035399426344187683935308624540308384645210168732291803906322857511266685974930533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (39493199102272833692876110279022269445243990919250910028200369872467752243042751173475592608193344411988202659076757546807439122369653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanH0) = N3.frac (39493199102272833692876110279022269445243990919250910028200369872467752243042751173475592608193344411988202659076757546807439122369653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4413906641 : Int) * (54686196340148054978373307358454960393911295376865530517380596281568558386889607958557424736347945687499576780473281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) = N3.frac (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) / (13 : Rat)) = N3.frac (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((39493199102272833692876110279022269445243990919250910028200369872467752243042751173475592608193344411988202659076757546807439122369653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanH0) - ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) / (13 : Rat))) = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((39493199102272833692876110279022269445243990919250910028200369872467752243042751173475592608193344411988202659076757546807439122369653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (241379765196809394792275052726618517182077042628859362914654379851755365760688287902163069823623871556761692636020414128959121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620676525220945993856519953739653125158075432091196406292139526126386463919022018751684182250511933995306484972069287212191558236281283692755555119513586354329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanH0) + ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) / (13 : Rat))) = N3.frac (620676525220945993856519953739653125158075432091196406292139526126386463919022018751684182250511933995306484972069287212191558236281283692755555119513586354329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2206953321 : Int) * 1099511627776 - (4413906641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082E0AtanUp - q11EdgeS000G005082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((620676525220945993856519953739653125158075432091196406292139526126386463919022018751684182250511933995306484972069287212191558236281283692755555119513586354329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanH0) + ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G005082E0AtanUp - q11EdgeS000G005082E0AtanDown)) = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082E0AtanSeries.lo = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_266f87b07442fb30
  have hBridge52 : q11EdgeS000G005082E0AtanSeries.hi = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bccd21c9a201a19a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanH0) - ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) / (13 : Rat))) = q11EdgeS000G005082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanH0) + ((q11EdgeS000G005082E0AtanDown * q11EdgeS000G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G005082E0AtanUp - q11EdgeS000G005082E0AtanDown)) = q11EdgeS000G005082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9bc5a104c655ee4 : q11EdgeS000G005082E0AtanShifted.lo = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e105a740380919c7 : q11EdgeS000G005082E0AtanShifted.hi = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanShifted_exact : atanS q11EdgeS000G005082E0AtanReduced = q11EdgeS000G005082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082E0AtanReduced q11EdgeS000G005082E0AtanRatio q11EdgeS000G005082E0AtanIndex q11EdgeS000G005082E0AtanSeries q11EdgeS000G005082E0AtanShifted
    q11EdgeS000G005082E0AtanIndex_exact q11EdgeS000G005082E0AtanRatio_exact q11EdgeS000G005082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0AtanSeries.lo = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_266f87b07442fb30
  have hBridge5 : q11EdgeS000G005082E0AtanSeries.hi = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bccd21c9a201a19a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082E0AtanSeries.lo) = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082E0AtanSeries.hi) = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082E0AtanShifted.lo = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9bc5a104c655ee4
  have hBridge17 : q11EdgeS000G005082E0AtanShifted.hi = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e105a740380919c7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082E0AtanSeries.lo) = q11EdgeS000G005082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082E0AtanSeries.hi) = q11EdgeS000G005082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d38384d22824539e : q11EdgeS000G005082E0AtanPositive.lo = N3.frac (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3335af4e9f14a327 : q11EdgeS000G005082E0AtanPositive.hi = N3.frac (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E0AtanPositive_exact : atanP q11EdgeS000G005082E0AtanMagnitude = q11EdgeS000G005082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082E0AtanMagnitude q11EdgeS000G005082E0AtanReduced q11EdgeS000G005082E0AtanShifted q11EdgeS000G005082E0AtanPositive
    q11EdgeS000G005082E0AtanReduced_exact q11EdgeS000G005082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0AtanMagnitude = N3.frac (187999791180859107769) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (187999791180859107769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187245080174609107768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082E0AtanShifted.lo = N3.frac (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9bc5a104c655ee4
  have hBridge24 : q11EdgeS000G005082E0AtanShifted.hi = N3.frac (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e105a740380919c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (620676525361565157305503823802237172374108608333642009628483151616837189165346888726820524608831122407801480812963691324555319564606737757229095931135427332249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082E0AtanShifted.hi) = N3.frac (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (620676525220945993856519953737980363385261542985285940176744059802314670013604023366685627398139269310584915136907297138313844806392925162787933649599899645799 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082E0AtanShifted.lo) = N3.frac (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082E0AtanPositive.lo = N3.frac (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d38384d22824539e
  have hBridge46 : q11EdgeS000G005082E0AtanPositive.hi = N3.frac (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3335af4e9f14a327
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082E0AtanShifted.hi) = q11EdgeS000G005082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082E0AtanShifted.lo) = q11EdgeS000G005082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082E0AtanValue_exact : atanI q11EdgeS000G005082E0AtanArgument = q11EdgeS000G005082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082E0AtanArgument q11EdgeS000G005082E0AtanMagnitude q11EdgeS000G005082E0AtanPositive q11EdgeS000G005082E0AtanValue
    q11EdgeS000G005082E0AtanMagnitude_exact q11EdgeS000G005082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0AtanArgument = N3.frac (187999791180859107769) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (187999791180859107769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187999791180859107769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082E0AtanPositive.lo = N3.frac (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d38384d22824539e
  have hBridge10 : q11EdgeS000G005082E0AtanPositive.hi = N3.frac (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3335af4e9f14a327
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722694943247 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1520232066631947015302465840150656323557323120242581086063042428535302249849740737287506603877038924107059338136851171837095424950013854173996080452063606720112748749737951232 rfl
  have hInt13 : (4620436130471427443144375833425972811724820343297599720268419442331577775220841032259567172575850289770453165324445426405304904532135652141165988009097023188967503203020999307 : Int) * 1099511627776 < ((1722694943247 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1428765532021687195392416757721327752674649699037615982782454764982504687331230569206831422299368131070174475593667696135108401472174296427747590053205231679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G005082E0AtanPositive.lo) = N3.frac (1722694943247) 1099511627776 := root129_rdn_cert (1722694943247 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722694943249 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1520232082844232765353408682220514821516910805213759951500427314900536629890163536052910678247666036780536809036434110145223631294393734740299617893045757625878453218101428223 rfl
  have hInt17 : (4620436130474109540850637389985835236489782470393488038580711414960207659932434219241868252878108979560546936557241989463368836104568874925592611585359566261435183042363749749 : Int) * 1099511627776 ≤ (1722694943249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1428765515809401445341473915651469254715062014066437117345069878617270307290807770441427347928741018396697004694084757826980195127794415861444052612223080774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G005082E0AtanPositive.hi) = N3.frac (1722694943249) 1099511627776 := root129_rup_cert (1722694943249 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082E0AtanValue.lo = N3.frac (1722694943247) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082E0AtanValue.hi = N3.frac (1722694943249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722694943247 : Int) * 1099511627776 = (1722694943247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082E0AtanPositive.lo) = q11EdgeS000G005082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722694943249 : Int) * 1099511627776 = (1722694943249 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082E0AtanPositive.hi) = q11EdgeS000G005082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082E0 : EV := ⟨⟨((-152913892377 : Rat) / 549755813888), ((-305827784501 : Rat) / 1099511627776)⟩, ⟨((1931008514215 : Rat) / 2199023255552), ((1931008514425 : Rat) / 2199023255552)⟩, ⟨((1722694943247 : Rat) / 1099511627776), ((1722694943249 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082E0AtU_exact : edge q11EdgeS000G005082E0U q11EdgeS000G005082Y = q11EdgeS000G005082E0 := by
  refine q11Edge082_exact q11EdgeS000G005082E0U q11EdgeS000G005082Y q11EdgeS000G005082E0LogArgument q11EdgeS000G005082E0AtanArgument q11EdgeS000G005082E0LogValue q11EdgeS000G005082E0AtanValue q11EdgeS000G005082E0
    q11EdgeS000G005082E0LogArgument_exact q11EdgeS000G005082E0AtanArgument_exact q11EdgeS000G005082E0LogValue_exact q11EdgeS000G005082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E0U = N3.frac (187999791180859107769) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (187999791180859107769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187999791180859107769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082E0LogValue.lo = N3.frac (1931008514215) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082E0LogValue.hi = N3.frac (1931008514425) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1931008514215 : Int) * (2199023255552 : Int) = (1931008514215 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) = N3.frac (1931008514215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1931008514425 : Int) * (2199023255552 : Int) = (1931008514425 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) = N3.frac (1931008514425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082E0AtanValue.lo = N3.frac (1722694943247) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082E0AtanValue.hi = N3.frac (1722694943249) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1931008514215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268014741337 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268014741337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187999791180859107769 : Int) * (-268014741337 : Int) * (171801749084653970742900162560000 : Int) = (-50386715404747967554149142147153 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) - (1 : Rat))) = N3.frac (-50386715404747967554149142147153) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1722694943247 : Int) * (1073760931779087317143126016 : Int) = (16251710425996625153671875 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.lo) = N3.frac (16251710425996625153671875) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-50386715404747967554149142147153 : Int) * 1073760931779087317143126016 + (16251710425996625153671875 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (-47786441736588507529561642147153 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.lo)) = N3.frac (-47786441736588507529561642147153) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1931008514425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268014741127 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268014741127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187999791180859107769 : Int) * (-268014741127 : Int) * (171801749084653970742900162560000 : Int) = (-50386715365268011406168729515663 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) - (1 : Rat))) = N3.frac (-50386715365268011406168729515663) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1722694943249 : Int) * (1073760931779087317143126016 : Int) = (16251710426015492928828125 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.hi) = N3.frac (16251710426015492928828125) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50386715365268011406168729515663 : Int) * 1073760931779087317143126016 + (16251710426015492928828125 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (-47786441697105532537556229515663 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.hi)) = N3.frac (-47786441697105532537556229515663) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-305827784754 : Int) * 171801749084653970742900162560000 ≤ (-47786441736588507529561642147153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2856958008330792163486856118272 rfl
  have hInt80 : (-47786441736588507529561642147153 : Int) * 1099511627776 < ((-305827784754 : Int)+1) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168944791076323178579413306441727 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.lo))) = N3.frac (-305827784754) 1099511627776 := root129_rdn_cert (-305827784754 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-305827784501 : Int)-1) * 171801749084653970742900162560000 < (-47786441697105532537556229515663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120806291574501994004767427264511 rfl
  have hInt84 : (-47786441697105532537556229515663 : Int) * 1099511627776 ≤ (-305827784501 : Int) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50995457510151976738132735295488 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.hi))) = N3.frac (-305827784501) 1099511627776 := root129_rup_cert (-305827784501 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082E0.g.lo = N3.frac (-152913892377) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-305827784754 : Int) * 549755813888 = (-152913892377 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.lo))) = q11EdgeS000G005082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082E0.g.hi = N3.frac (-305827784501) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-305827784501 : Int) * 1099511627776 = (-305827784501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E0AtanValue.hi))) = q11EdgeS000G005082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082E0.l.lo = N3.frac (1931008514215) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1931008514215 : Int) * 2199023255552 = (1931008514215 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.lo) = q11EdgeS000G005082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082E0.l.hi = N3.frac (1931008514425) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1931008514425 : Int) * 2199023255552 = (1931008514425 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E0LogValue.hi) = q11EdgeS000G005082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082E0.a.lo = N3.frac (1722694943247) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722694943247 : Int) * 1099511627776 = (1722694943247 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082E0AtanValue.lo = q11EdgeS000G005082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082E0.a.hi = N3.frac (1722694943249) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722694943249 : Int) * 1099511627776 = (1722694943249 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082E0AtanValue.hi = q11EdgeS000G005082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082E0_exact : edge (q11EdgeS000G005082X) q11EdgeS000G005082Y = q11EdgeS000G005082E0 := by
  rw [q11EdgeS000G005082E0U_exact]
  exact q11EdgeS000G005082E0AtU_exact

end Li2Lean.P0.Q11Data
end
