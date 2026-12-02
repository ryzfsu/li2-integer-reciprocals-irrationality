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
def q11EdgeS000G005082P02U : Rat := ((148936596043905405269 : Rat) / 78126390273907405000)
def q11EdgeS000G005082P02LogArgument : Rat := ((22182679229848414102997395759835132962361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082P02AtanArgument : Rat := ((148936596043905405269 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082P02U_exact : q11EdgeS000G005082X - pinnedEdge 2 = q11EdgeS000G005082P02U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (16 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (148936596043905405269 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 2) = N3.frac (148936596043905405269) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P02U = N3.frac (148936596043905405269) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148936596043905405269 : Int) * 78126390273907405000 = (148936596043905405269 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 2) = q11EdgeS000G005082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P02LogArgument_exact : q11EdgeS000G005082P02U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P02LogArgument := by
  have hBridge1 : q11EdgeS000G005082P02U = N3.frac (148936596043905405269) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148936596043905405269 : Int) * (148936596043905405269 : Int) * (6103732857230893568861166513834025000000 : Int) = (22182109641145459215458333259835132962361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082P02U * q11EdgeS000G005082P02U) = N3.frac (22182109641145459215458333259835132962361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02U ^ 2) = (q11EdgeS000G005082P02U * q11EdgeS000G005082P02U) := pow_two q11EdgeS000G005082P02U
  have hBridge8 : (q11EdgeS000G005082P02U ^ 2) = N3.frac (22182109641145459215458333259835132962361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22182109641145459215458333259835132962361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (22182679229848414102997395759835132962361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P02U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (22182679229848414102997395759835132962361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P02LogArgument = N3.frac (22182679229848414102997395759835132962361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22182679229848414102997395759835132962361 : Int) * 6103732857230893568861166513834025000000 = (22182679229848414102997395759835132962361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P02U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P02AtanArgument_exact : q11EdgeS000G005082P02U / q11EdgeS000G005082Y = q11EdgeS000G005082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P02U = N3.frac (148936596043905405269) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148936596043905405269 : Int) * 15625278054781481 * (754711006250000000 : Int) = (148936596043905405269 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P02U / q11EdgeS000G005082Y) = N3.frac (148936596043905405269) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P02AtanArgument = N3.frac (148936596043905405269) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148936596043905405269 : Int) * 754711006250000000 = (148936596043905405269 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P02U / q11EdgeS000G005082Y) = q11EdgeS000G005082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P02LogK : Int := 2
def q11EdgeS000G005082P02LogDown : Rat := ((998983503985 : Rat) / 1099511627776)
def q11EdgeS000G005082P02LogUp : Rat := ((499491751993 : Rat) / 549755813888)
def q11EdgeS000G005082P02LogY : Rat := ((-100528123791 : Rat) / 2098495131761)
theorem q11EdgeS000G005082P02LogK_exact : logRed q11EdgeS000G005082P02LogArgument = q11EdgeS000G005082P02LogK := by
  have hBridge1 : q11EdgeS000G005082P02LogArgument = N3.frac (22182679229848414102997395759835132962361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-497667204091282756823361059437955888759 : Int) * 22182679229848414102997395759835132962361 + (1808662372648597257279344465157839293130 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P02LogArgument.num = (22182679229848414102997395759835132962361 : Int) ∧ q11EdgeS000G005082P02LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (-497667204091282756823361059437955888759) (1808662372648597257279344465157839293130) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22182679229848414102997395759835132962361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22182679229848414102997395759835132962361 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22182679229848414102997395759835132962361 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (22182679229848414102997395759835132962361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (22182679229848414102997395759835132962361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P02LogArgument / pow2z (2 : Int)) = N3.frac (22182679229848414102997395759835132962361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (22182679229848414102997395759835132962361 : Int) * 3 ≤ (4 : Int) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31111688026149054792786476941839001112917 rfl
  have hBridge42 : (q11EdgeS000G005082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24414931428923574275444666055336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414931428923574275444666055336099999999 rfl
  have hInt45 : (2 : Int) * 24414931428923574275444666055336100000000 ≤ (22182679229848414102997395759835132962361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17718174831698093758102855168833198887083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22182679229848414102997395759835132962361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G005082P02LogDown_exact : rdn (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK) = q11EdgeS000G005082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogArgument = N3.frac (22182679229848414102997395759835132962361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22182679229848414102997395759835132962361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (22182679229848414102997395759835132962361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK) = N3.frac (22182679229848414102997395759835132962361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24414931428923574275444666055336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998983503985 : Int) * 24414931428923574275444666055336100000000 ≤ (22182679229848414102997395759835132962361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23920629664661492647362319974577550139136 rfl
  have hInt18 : (22182679229848414102997395759835132962361 : Int) * 1099511627776 < ((998983503985 : Int)+1) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494301764262081628082346080758549860863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK)) = N3.frac (998983503985) 1099511627776 := root129_rdn_cert (998983503985 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P02LogDown = N3.frac (998983503985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998983503985 : Int) * 1099511627776 = (998983503985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK)) = q11EdgeS000G005082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P02LogUp_exact : rup (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK) = q11EdgeS000G005082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogArgument = N3.frac (22182679229848414102997395759835132962361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22182679229848414102997395759835132962361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (22182679229848414102997395759835132962361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK) = N3.frac (22182679229848414102997395759835132962361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24414931428923574275444666055336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998983503986 : Int)-1) * 24414931428923574275444666055336100000000 < (22182679229848414102997395759835132962361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23920629664661492647362319974577550139135 rfl
  have hInt18 : (22182679229848414102997395759835132962361 : Int) * 1099511627776 ≤ (998983503986 : Int) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494301764262081628082346080758549860864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK)) = N3.frac (998983503986) 1099511627776 := root129_rup_cert (998983503986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P02LogUp = N3.frac (499491751993) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998983503986 : Int) * 549755813888 = (499491751993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P02LogArgument / pow2z q11EdgeS000G005082P02LogK)) = q11EdgeS000G005082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P02LogY_exact : logCoordinate q11EdgeS000G005082P02LogDown = q11EdgeS000G005082P02LogY := by
  have hBridge1 : q11EdgeS000G005082P02LogDown = N3.frac (998983503985) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998983503985 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100528123791 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P02LogDown - (1 : Rat)) = N3.frac (-100528123791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998983503985 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098495131761 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P02LogDown + (1 : Rat)) = N3.frac (2098495131761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100528123791 : Int) * 1099511627776 * (2098495131761 : Int) = (-100528123791 : Int) * 1099511627776 * (2098495131761 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P02LogDown - (1 : Rat)) / (q11EdgeS000G005082P02LogDown + (1 : Rat))) = N3.frac (-100528123791) (2098495131761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P02LogDown = ((q11EdgeS000G005082P02LogDown - (1 : Rat)) / (q11EdgeS000G005082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P02LogDown = N3.frac (-100528123791) (2098495131761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt23 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100528123791 : Int) * 2098495131761 = (-100528123791 : Int) * 2098495131761 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P02LogDown = q11EdgeS000G005082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P02LogH0 : Rat := ((91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236 : Rat) / 91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055)
def q11EdgeS000G005082P02LogH1 : Rat := ((20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503 : Rat) / 62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365)
def q11EdgeS000G005082P02LogH2 : Rat := ((940920788419275166131657369542006699904786248746315254156730201269776229536 : Rat) / 4696891043742041486428950045600378425922030344310095044783946903437162600855)
def q11EdgeS000G005082P02LogH3 : Rat := ((30528287638394115633923899525863648267557409564433 : Rat) / 213316549098406531813772562425862216368449789343051)
def q11EdgeS000G005082P02LogH4 : Rat := ((48531453131327231842477460 : Rat) / 435964499984437058345150979)
def q11EdgeS000G005082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P02LogP1 : Rat := ((10105903672938620211681 : Rat) / 4403681818024616750961121)
def q11EdgeS000G005082P02LogP2 : Rat := ((102129289046714294472561878287040085248845761 : Rat) / 19392413554400593801252051129623837851677253576641)
def q11EdgeS000G005082P02LogP3 : Rat := ((1032108757291799982949009394803580065971655932346738285750739534241 : Rat) / 85398018977128027025980909920006880471309642623819909905162670971584774561)
def q11EdgeS000G005082P02LogP4 : Rat := ((10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121 : Rat) / 376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881)
def q11EdgeS000G005082P02LogP5 : Rat := ((105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401 : Rat) / 1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601)
def q11EdgeS000G005082P02LogP6 : Rat := ((1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081 : Rat) / 7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721)
theorem q11EdgeS000G005082P02LogH6_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 6 0 = q11EdgeS000G005082P02LogH6 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P02LogH5_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 5 1 = q11EdgeS000G005082P02LogH5 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10105903672938620211681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403681818024616750961121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH6)) = q11EdgeS000G005082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 5 0 q11EdgeS000G005082P02LogH6 q11EdgeS000G005082P02LogH5 q11EdgeS000G005082P02LogH6_exact hBridge32
theorem q11EdgeS000G005082P02LogH4_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 4 2 = q11EdgeS000G005082P02LogH4 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH4 = N3.frac (48531453131327231842477460) (435964499984437058345150979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48440499998270784260572331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10105903672938620211681 : Int) * (1 : Int) * (48440499998270784260572331 : Int) = (10105903672938620211681 : Int) * 4403681818024616750961121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH5) = N3.frac (10105903672938620211681) (48440499998270784260572331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48440499998270784260572331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435964499984437058345150979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48440499998270784260572331 + (10105903672938620211681 : Int) * 9) * (435964499984437058345150979 : Int) = (48531453131327231842477460 : Int) * 9 * 48440499998270784260572331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH5)) = N3.frac (48531453131327231842477460) (435964499984437058345150979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435964499984437058345150979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435964499984437058345150979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48531453131327231842477460 : Int) * 435964499984437058345150979 = (48531453131327231842477460 : Int) * 435964499984437058345150979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH5)) = q11EdgeS000G005082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 4 1 q11EdgeS000G005082P02LogH5 q11EdgeS000G005082P02LogH4 q11EdgeS000G005082P02LogH5_exact hBridge32
theorem q11EdgeS000G005082P02LogH3_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 3 3 = q11EdgeS000G005082P02LogH3 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH3 = N3.frac (30528287638394115633923899525863648267557409564433) (213316549098406531813772562425862216368449789343051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P02LogH4 = N3.frac (48531453131327231842477460) (435964499984437058345150979) := rfl
  have hInt19 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435964499984437058345150979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213316549098406531813772562425862216368449789343051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10105903672938620211681 : Int) * (48531453131327231842477460 : Int) * (213316549098406531813772562425862216368449789343051 : Int) = (54494910050325374813533465026188786350296801140 : Int) * 4403681818024616750961121 * 435964499984437058345150979 := rfl
  have hBridge23 : ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH4) = N3.frac (54494910050325374813533465026188786350296801140) (213316549098406531813772562425862216368449789343051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213316549098406531813772562425862216368449789343051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213316549098406531813772562425862216368449789343051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213316549098406531813772562425862216368449789343051 + (54494910050325374813533465026188786350296801140 : Int) * 7) * (213316549098406531813772562425862216368449789343051 : Int) = (30528287638394115633923899525863648267557409564433 : Int) * 7 * 213316549098406531813772562425862216368449789343051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH4)) = N3.frac (30528287638394115633923899525863648267557409564433) (213316549098406531813772562425862216368449789343051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213316549098406531813772562425862216368449789343051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213316549098406531813772562425862216368449789343051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30528287638394115633923899525863648267557409564433 : Int) * 213316549098406531813772562425862216368449789343051 = (30528287638394115633923899525863648267557409564433 : Int) * 213316549098406531813772562425862216368449789343051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH4)) = q11EdgeS000G005082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 3 2 q11EdgeS000G005082P02LogH4 q11EdgeS000G005082P02LogH3 q11EdgeS000G005082P02LogH4_exact hBridge32
theorem q11EdgeS000G005082P02LogH2_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 2 4 = q11EdgeS000G005082P02LogH2 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH2 = N3.frac (940920788419275166131657369542006699904786248746315254156730201269776229536) (4696891043742041486428950045600378425922030344310095044783946903437162600855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P02LogH3 = N3.frac (30528287638394115633923899525863648267557409564433) (213316549098406531813772562425862216368449789343051) := rfl
  have hInt19 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213316549098406531813772562425862216368449789343051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (939378208748408297285790009120075685184406068862019008956789380687432520171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10105903672938620211681 : Int) * (30528287638394115633923899525863648267557409564433 : Int) * (939378208748408297285790009120075685184406068862019008956789380687432520171 : Int) = (308515934173373769173472084386202944076035976859249039988164116468741873 : Int) * 4403681818024616750961121 * 213316549098406531813772562425862216368449789343051 := rfl
  have hBridge23 : ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH3) = N3.frac (308515934173373769173472084386202944076035976859249039988164116468741873) (939378208748408297285790009120075685184406068862019008956789380687432520171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (939378208748408297285790009120075685184406068862019008956789380687432520171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4696891043742041486428950045600378425922030344310095044783946903437162600855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 939378208748408297285790009120075685184406068862019008956789380687432520171 + (308515934173373769173472084386202944076035976859249039988164116468741873 : Int) * 5) * (4696891043742041486428950045600378425922030344310095044783946903437162600855 : Int) = (940920788419275166131657369542006699904786248746315254156730201269776229536 : Int) * 5 * 939378208748408297285790009120075685184406068862019008956789380687432520171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH3)) = N3.frac (940920788419275166131657369542006699904786248746315254156730201269776229536) (4696891043742041486428950045600378425922030344310095044783946903437162600855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4696891043742041486428950045600378425922030344310095044783946903437162600855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4696891043742041486428950045600378425922030344310095044783946903437162600855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (940920788419275166131657369542006699904786248746315254156730201269776229536 : Int) * 4696891043742041486428950045600378425922030344310095044783946903437162600855 = (940920788419275166131657369542006699904786248746315254156730201269776229536 : Int) * 4696891043742041486428950045600378425922030344310095044783946903437162600855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH3)) = q11EdgeS000G005082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 2 3 q11EdgeS000G005082P02LogH3 q11EdgeS000G005082P02LogH2 q11EdgeS000G005082P02LogH3_exact hBridge32
theorem q11EdgeS000G005082P02LogH1_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 1 5 = q11EdgeS000G005082P02LogH1 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH1 = N3.frac (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503) (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P02LogH2 = N3.frac (940920788419275166131657369542006699904786248746315254156730201269776229536) (4696891043742041486428950045600378425922030344310095044783946903437162600855) := rfl
  have hInt19 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4696891043742041486428950045600378425922030344310095044783946903437162600855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20683613690569492973104178581254101879665416925276442756145865975690982735367733358623026477346358455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10105903672938620211681 : Int) * (940920788419275166131657369542006699904786248746315254156730201269776229536 : Int) * (20683613690569492973104178581254101879665416925276442756145865975690982735367733358623026477346358455 : Int) = (9508854851630655246589479716115509148931263372266643434795437349250880077352820355746582364410016 : Int) * 4403681818024616750961121 * 4696891043742041486428950045600378425922030344310095044783946903437162600855 := rfl
  have hBridge23 : ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH2) = N3.frac (9508854851630655246589479716115509148931263372266643434795437349250880077352820355746582364410016) (20683613690569492973104178581254101879665416925276442756145865975690982735367733358623026477346358455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20683613690569492973104178581254101879665416925276442756145865975690982735367733358623026477346358455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20683613690569492973104178581254101879665416925276442756145865975690982735367733358623026477346358455 + (9508854851630655246589479716115509148931263372266643434795437349250880077352820355746582364410016 : Int) * 3) * (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 : Int) = (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503 : Int) * 3 * 20683613690569492973104178581254101879665416925276442756145865975690982735367733358623026477346358455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH2)) = N3.frac (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503) (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503 : Int) * 62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 = (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503 : Int) * 62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH2)) = q11EdgeS000G005082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 1 4 q11EdgeS000G005082P02LogH2 q11EdgeS000G005082P02LogH1 q11EdgeS000G005082P02LogH2_exact hBridge32
theorem q11EdgeS000G005082P02LogH0_exact : hsum (q11EdgeS000G005082P02LogY ^ 2) 0 6 = q11EdgeS000G005082P02LogH0 := by
  have hBridge1 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt2 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge6 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge8 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P02LogH0 = N3.frac (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236) (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P02LogH1 = N3.frac (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503) (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365) := rfl
  have hInt19 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10105903672938620211681 : Int) * (20712140255124384938843947020402448407112210715393242686450252287738735375599791819690266224439588503 : Int) * (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) = (69771631426227124013611983721580398688980512178141554225529010378499409107234473890704047660119607820691804744094131301181 : Int) * 4403681818024616750961121 * 62050841071708478919312535743762305638996250775829328268437597927072948206103200075869079432039075365 := rfl
  have hBridge23 : ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH1) = N3.frac (69771631426227124013611983721580398688980512178141554225529010378499409107234473890704047660119607820691804744094131301181) (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 + (69771631426227124013611983721580398688980512178141554225529010378499409107234473890704047660119607820691804744094131301181 : Int) * 1) * (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) = (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236 : Int) * 1 * 91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH1)) = N3.frac (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236) (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236 : Int) * 91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 = (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236 : Int) * 91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P02LogY ^ 2) * q11EdgeS000G005082P02LogH1)) = q11EdgeS000G005082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 0 5 q11EdgeS000G005082P02LogH1 q11EdgeS000G005082P02LogH0 q11EdgeS000G005082P02LogH1_exact hBridge32
theorem q11EdgeS000G005082P02LogP0_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P02LogP0 := by
  have hBridge1 : q11EdgeS000G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P02LogP1_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P02LogP1 := by
  have hBridge1 : q11EdgeS000G005082P02LogP1 = N3.frac (10105903672938620211681) (4403681818024616750961121) := rfl
  have hBridge2 : q11EdgeS000G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt4 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge8 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge10 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10105903672938620211681 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 1 * 4403681818024616750961121 := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogP0 * (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10105903672938620211681 : Int) * 4403681818024616750961121 = (10105903672938620211681 : Int) * 4403681818024616750961121 := rfl
  have hBridge19 : (q11EdgeS000G005082P02LogP0 * (q11EdgeS000G005082P02LogY ^ 2)) = q11EdgeS000G005082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 0 q11EdgeS000G005082P02LogP0 q11EdgeS000G005082P02LogP1 q11EdgeS000G005082P02LogP0_exact hBridge19
theorem q11EdgeS000G005082P02LogP2_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P02LogP2 := by
  have hBridge1 : q11EdgeS000G005082P02LogP2 = N3.frac (102129289046714294472561878287040085248845761) (19392413554400593801252051129623837851677253576641) := rfl
  have hBridge2 : q11EdgeS000G005082P02LogP1 = N3.frac (10105903672938620211681) (4403681818024616750961121) := rfl
  have hBridge3 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt4 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge8 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge10 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge9.trans hBridge8
  have hInt11 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19392413554400593801252051129623837851677253576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10105903672938620211681 : Int) * (10105903672938620211681 : Int) * (19392413554400593801252051129623837851677253576641 : Int) = (102129289046714294472561878287040085248845761 : Int) * 4403681818024616750961121 * 4403681818024616750961121 := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogP1 * (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (102129289046714294472561878287040085248845761) (19392413554400593801252051129623837851677253576641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19392413554400593801252051129623837851677253576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19392413554400593801252051129623837851677253576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102129289046714294472561878287040085248845761 : Int) * 19392413554400593801252051129623837851677253576641 = (102129289046714294472561878287040085248845761 : Int) * 19392413554400593801252051129623837851677253576641 := rfl
  have hBridge19 : (q11EdgeS000G005082P02LogP1 * (q11EdgeS000G005082P02LogY ^ 2)) = q11EdgeS000G005082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 1 q11EdgeS000G005082P02LogP1 q11EdgeS000G005082P02LogP2 q11EdgeS000G005082P02LogP1_exact hBridge19
theorem q11EdgeS000G005082P02LogP3_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P02LogP3 := by
  have hBridge1 : q11EdgeS000G005082P02LogP3 = N3.frac (1032108757291799982949009394803580065971655932346738285750739534241) (85398018977128027025980909920006880471309642623819909905162670971584774561) := rfl
  have hBridge2 : q11EdgeS000G005082P02LogP2 = N3.frac (102129289046714294472561878287040085248845761) (19392413554400593801252051129623837851677253576641) := rfl
  have hBridge3 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt4 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge8 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge10 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge9.trans hBridge8
  have hInt11 : (19392413554400593801252051129623837851677253576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85398018977128027025980909920006880471309642623819909905162670971584774561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102129289046714294472561878287040085248845761 : Int) * (10105903672938620211681 : Int) * (85398018977128027025980909920006880471309642623819909905162670971584774561 : Int) = (1032108757291799982949009394803580065971655932346738285750739534241 : Int) * 19392413554400593801252051129623837851677253576641 * 4403681818024616750961121 := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogP2 * (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (1032108757291799982949009394803580065971655932346738285750739534241) (85398018977128027025980909920006880471309642623819909905162670971584774561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85398018977128027025980909920006880471309642623819909905162670971584774561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85398018977128027025980909920006880471309642623819909905162670971584774561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1032108757291799982949009394803580065971655932346738285750739534241 : Int) * 85398018977128027025980909920006880471309642623819909905162670971584774561 = (1032108757291799982949009394803580065971655932346738285750739534241 : Int) * 85398018977128027025980909920006880471309642623819909905162670971584774561 := rfl
  have hBridge19 : (q11EdgeS000G005082P02LogP2 * (q11EdgeS000G005082P02LogY ^ 2)) = q11EdgeS000G005082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 2 q11EdgeS000G005082P02LogP2 q11EdgeS000G005082P02LogP3 q11EdgeS000G005082P02LogP2_exact hBridge19
theorem q11EdgeS000G005082P02LogP4_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P02LogP4 := by
  have hBridge1 : q11EdgeS000G005082P02LogP4 = N3.frac (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121) (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881) := rfl
  have hBridge2 : q11EdgeS000G005082P02LogP3 = N3.frac (1032108757291799982949009394803580065971655932346738285750739534241) (85398018977128027025980909920006880471309642623819909905162670971584774561) := rfl
  have hBridge3 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt4 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge8 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge10 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge9.trans hBridge8
  have hInt11 : (85398018977128027025980909920006880471309642623819909905162670971584774561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1032108757291799982949009394803580065971655932346738285750739534241 : Int) * (10105903672938620211681 : Int) * (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 : Int) = (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121 : Int) * 85398018977128027025980909920006880471309642623819909905162670971584774561 * 4403681818024616750961121 := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogP3 * (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121) (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121 : Int) * 376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 = (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121 : Int) * 376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 := rfl
  have hBridge19 : (q11EdgeS000G005082P02LogP3 * (q11EdgeS000G005082P02LogY ^ 2)) = q11EdgeS000G005082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 3 q11EdgeS000G005082P02LogP3 q11EdgeS000G005082P02LogP4 q11EdgeS000G005082P02LogP3_exact hBridge19
theorem q11EdgeS000G005082P02LogP5_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P02LogP5 := by
  have hBridge1 : q11EdgeS000G005082P02LogP5 = N3.frac (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401) (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601) := rfl
  have hBridge2 : q11EdgeS000G005082P02LogP4 = N3.frac (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121) (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881) := rfl
  have hBridge3 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt4 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge8 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge10 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge9.trans hBridge8
  have hInt11 : (376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10430391681187316363420974583989108896228753957562433655356778840662957840583582767669121 : Int) * (10105903672938620211681 : Int) * (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 : Int) = (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401 : Int) * 376065703464899872238257792386438215993916671368662595566288472285290595188504242884055026860842881 * 4403681818024616750961121 := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogP4 * (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401) (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401 : Int) * 1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 = (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401 : Int) * 1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 := rfl
  have hBridge19 : (q11EdgeS000G005082P02LogP4 * (q11EdgeS000G005082P02LogY ^ 2)) = q11EdgeS000G005082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 4 q11EdgeS000G005082P02LogP4 q11EdgeS000G005082P02LogP5 q11EdgeS000G005082P02LogP4_exact hBridge19
theorem q11EdgeS000G005082P02LogP6_exact : (q11EdgeS000G005082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P02LogP6 := by
  have hBridge1 : q11EdgeS000G005082P02LogP6 = N3.frac (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081) (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721) := rfl
  have hBridge2 : q11EdgeS000G005082P02LogP5 = N3.frac (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401) (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601) := rfl
  have hBridge3 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hInt4 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge8 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge10 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge9.trans hBridge8
  have hInt11 : (1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105408533601099330204633493880600718291745209877291523749172571724312186910536186973407433904875286195987202401 : Int) * (10105903672938620211681 : Int) * (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 : Int) = (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081 : Int) * 1656073700731016684333353023238785964169003064943074779886155669197657897141410087034786397857781859221880163462376920629601 * 4403681818024616750961121 := rfl
  have hBridge15 : (q11EdgeS000G005082P02LogP5 * (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081) (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081 : Int) * 7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 = (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081 : Int) * 7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 := rfl
  have hBridge19 : (q11EdgeS000G005082P02LogP5 * (q11EdgeS000G005082P02LogY ^ 2)) = q11EdgeS000G005082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02LogY ^ 2) 5 q11EdgeS000G005082P02LogP5 q11EdgeS000G005082P02LogP6 q11EdgeS000G005082P02LogP5_exact hBridge19
def q11EdgeS000G005082P02LogPositive : QI := ⟨((709411082405 : Rat) / 549755813888), ((354705541203 : Rat) / 274877906944)⟩
theorem q11EdgeS000G005082P02LogPositive_exact : logPos q11EdgeS000G005082P02LogArgument q11EdgeS000G005082P02LogK = q11EdgeS000G005082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P02LogArgument q11EdgeS000G005082P02LogK q11EdgeS000G005082P02LogDown q11EdgeS000G005082P02LogUp q11EdgeS000G005082P02LogY q11EdgeS000G005082P02LogH0 q11EdgeS000G005082P02LogP6 q11EdgeS000G005082P02LogPositive
    q11EdgeS000G005082P02LogDown_exact q11EdgeS000G005082P02LogUp_exact q11EdgeS000G005082P02LogY_exact q11EdgeS000G005082P02LogH0_exact q11EdgeS000G005082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02LogDown = N3.frac (998983503985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P02LogUp = N3.frac (499491751993) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082P02LogY = N3.frac (-100528123791) (2098495131761) := rfl
  have hBridge7 : q11EdgeS000G005082P02LogH0 = N3.frac (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236) (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055) := rfl
  have hBridge8 : q11EdgeS000G005082P02LogP6 = N3.frac (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081) (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998983503985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998983503984 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098495131761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098495131760 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100528123791 : Int) * 1 < (0 : Int) * 2098495131761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100528123790 rfl
  have hBridge16 : q11EdgeS000G005082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082P02LogY) = N3.frac (100528123791) (2098495131761) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100528123791) (2098495131761))
  have hInt18 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100528123791 : Int) * (91153825171632144762348028261854808427984149084047254447964090816249683751884789260803955929838121865024100795174824765929236 : Int) * (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) = (-9163523020877008070184154860932506744916980647706901658438609489498714442574075424380047465897275225438086597935796319556066835754053676 : Int) * 2098495131761 * 91084053540205917638334416278133228029295168571869112893738561805871184342777554786913251882178002257203408990430730634628055 := rfl
  have hBridge22 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0) = N3.frac (-9163523020877008070184154860932506744916980647706901658438609489498714442574075424380047465897275225438086597935796319556066835754053676) (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9163523020877008070184154860932506744916980647706901658438609489498714442574075424380047465897275225438086597935796319556066835754053676 : Int) * (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) = (-18327046041754016140368309721865013489833961295413803316877218978997428885148150848760094931794550450876173195871592639112133671508107352 : Int) * 1 * 191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) = N3.frac (-18327046041754016140368309721865013489833961295413803316877218978997428885148150848760094931794550450876173195871592639112133671508107352) (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15303950719291048962178962549656550424804707238688797223457874935011734514581648315118300703347154620528050361610768681581946618288140450787180533728689868661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100528123791 : Int) * (1065248486878423684473393791753132735623617548129769616881179441606805299394011047475532265877566733799731037956456081642393611446081 : Int) * (15303950719291048962178962549656550424804707238688797223457874935011734514581648315118300703347154620528050361610768681581946618288140450787180533728689868661681 : Int) = (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * 2098495131761 * 7292821645217918635317589625696331777502608251707834124066029661232264227914425043131264356278490905586055792692606549270508187942649898749192742721 := rfl
  have hBridge32 : ((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) = N3.frac (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071) (15303950719291048962178962549656550424804707238688797223457874935011734514581648315118300703347154620528050361610768681581946618288140450787180533728689868661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098495131761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100528123791 : Int) * (-100528123791 : Int) * (4403681818024616750961121 : Int) = (10105903672938620211681 : Int) * 2098495131761 * 2098495131761 := rfl
  have hBridge37 : (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) = N3.frac (10105903672938620211681) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082P02LogY ^ 2) = (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogY) := pow_two q11EdgeS000G005082P02LogY
  have hBridge39 : (q11EdgeS000G005082P02LogY ^ 2) = N3.frac (10105903672938620211681) (4403681818024616750961121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403681818024616750961121 - (10105903672938620211681 : Int) * 1) * (4403681818024616750961121 : Int) = (4393575914351678130749440 : Int) * 1 * 4403681818024616750961121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2)) = N3.frac (4393575914351678130749440) (4403681818024616750961121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15303950719291048962178962549656550424804707238688797223457874935011734514581648315118300703347154620528050361610768681581946618288140450787180533728689868661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403681818024616750961121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15268830050229192937402144973852410272002333631500318075527995470476266562346828203037057633164673069660124352745482537813171615673165193025345441927947710627840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4393575914351678130749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * 4403681818024616750961121 * (15268830050229192937402144973852410272002333631500318075527995470476266562346828203037057633164673069660124352745482537813171615673165193025345441927947710627840 : Int) = (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * 15303950719291048962178962549656550424804707238688797223457874935011734514581648315118300703347154620528050361610768681581946618288140450787180533728689868661681 * (4393575914351678130749440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))) = N3.frac (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071) (15268830050229192937402144973852410272002333631500318075527995470476266562346828203037057633164673069660124352745482537813171615673165193025345441927947710627840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15268830050229192937402144973852410272002333631500318075527995470476266562346828203037057633164673069660124352745482537813171615673165193025345441927947710627840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * (7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 : Int) = (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * 1 * 15268830050229192937402144973852410272002333631500318075527995470476266562346828203037057633164673069660124352745482537813171615673165193025345441927947710627840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2)))) = N3.frac (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071) (7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G005082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G005082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499491751993 : Int) * 1099511627776 - (998983503985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G005082P02LogUp - q11EdgeS000G005082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998983503985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998983503985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998983503985 : Int) = (1 : Int) * 1099511627776 * (998983503985 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082P02LogUp - q11EdgeS000G005082P02LogDown) / q11EdgeS000G005082P02LogDown) = N3.frac (1) (998983503985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18327046041754016140368309721865013489833961295413803316877218978997428885148150848760094931794550450876173195871592639112133671508107352 : Int) * 7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 - (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * 191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855) * (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 : Int) = (-8052126807026471670082991766450252212434564205870070361565477766056073758125310278015742883057688794436556879533565617812726398471416566498395481007602961332069 : Int) * 191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 * 7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) = N3.frac (-8052126807026471670082991766450252212434564205870070361565477766056073758125310278015742883057688794436556879533565617812726398471416566498395481007602961332069) (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8052126807026471670082991766450252212434564205870070361565477766056073758125310278015742883057688794436556879533565617812726398471416566498395481007602961332069 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120) * (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 : Int) = (10334671467818469389585328931426489433402773198307315342420956564863314943853507293353159182369514050360211313392562525961740150482168088203103274807773815861579487297394669483 : Int) * 83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogK : Rat) * L2.lo)) = N3.frac (10334671467818469389585328931426489433402773198307315342420956564863314943853507293353159182369514050360211313392562525961740150482168088203103274807773815861579487297394669483) (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18327046041754016140368309721865013489833961295413803316877218978997428885148150848760094931794550450876173195871592639112133671508107352 : Int) * 7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 + (107087431757089615319687655743249802558825500461629380578141850243933179085515959864641885667754753865282905586191536643001347564999185289813071 : Int) * 191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855) * (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 : Int) = (-8052126807026469314159493110478715179306137854374414067404467610209701039004604911485803001706571772315072188928980581588803502257610420468749051025526585444507 : Int) * 191139442935180395645528494832162211576448023140185180259992087248698293090790105021276920786968108094385823160752308071257299426452154855 * 7634415025114596468701072486926205136001166815750159037763997735238133281173414101518528816582336534830062176372741268906585807836582596512672720963973855313920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) = N3.frac (-8052126807026469314159493110478715179306137854374414067404467610209701039004604911485803001706571772315072188928980581588803502257610420468749051025526585444507) (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998983503985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16795713055252112231142359471237651299202566994650349883080795017523893218581511023340763396481140376626136788020030791594488777240481712327879986120742481690624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8052126807026469314159493110478715179306137854374414067404467610209701039004604911485803001706571772315072188928980581588803502257610420468749051025526585444507 : Int) * 998983503985 + (1 : Int) * 83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120) * (16795713055252112231142359471237651299202566994650349883080795017523893218581511023340763396481140376626136788020030791594488777240481712327879986120742481690624 : Int) = (-1610425361388481059629189977289949536849331420701435095321923736235081337181745296411291211339242500199931212549103534088124184326387913190445791006929007388703 : Int) * 83978565276260561155711797356188256496012834973251749415403975087619466092907555116703816982405701883130683940100153957972443886202408561639399930603712408453120 * 998983503985 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogUp - q11EdgeS000G005082P02LogDown) / q11EdgeS000G005082P02LogDown)) = N3.frac (-1610425361388481059629189977289949536849331420701435095321923736235081337181745296411291211339242500199931212549103534088124184326387913190445791006929007388703) (16795713055252112231142359471237651299202566994650349883080795017523893218581511023340763396481140376626136788020030791594488777240481712327879986120742481690624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16795713055252112231142359471237651299202566994650349883080795017523893218581511023340763396481140376626136788020030791594488777240481712327879986120742481690624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1610425361388481059629189977289949536849331420701435095321923736235081337181745296411291211339242500199931212549103534088124184326387913190445791006929007388703 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16795713055252112231142359471237651299202566994650349883080795017523893218581511023340763396481140376626136788020030791594488777240481712327879986120742481690624) * (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 : Int) = (10334671467826486583580327768950238370103530291457956917084870745125610721274256170509848421732926087605991156794744089447683643821675888158672676905987273113303043802713065557 : Int) * 16795713055252112231142359471237651299202566994650349883080795017523893218581511023340763396481140376626136788020030791594488777240481712327879986120742481690624 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogUp - q11EdgeS000G005082P02LogDown) / q11EdgeS000G005082P02LogDown)) + ((q11EdgeS000G005082P02LogK : Rat) * L2.hi)) = N3.frac (10334671467826486583580327768950238370103530291457956917084870745125610721274256170509848421732926087605991156794744089447683643821675888158672676905987273113303043802713065557) (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418822164810 : Int) * 8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 ≤ (10334671467818469389585328931426489433402773198307315342420956564863314943853507293353159182369514050360211313392562525961740150482168088203103274807773815861579487297394669483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4321048508222629391725679247915294161180504917693031938450430645334928085512156865587243849660515253157039082182036616416930125890691848379224633535703256769928047158842359808 rfl
  have hInt115 : (10334671467818469389585328931426489433402773198307315342420956564863314943853507293353159182369514050360211313392562525961740150482168088203103274807773815861579487297394669483 : Int) * 1099511627776 < ((1418822164810 : Int)+1) * 8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3687771575038913992417367832714841994521402714491163524291800255202511841866264452152606860484071489542649251338867348386044945654185066755148071027791655230071952841157640191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogK : Rat) * L2.lo))) = N3.frac (1418822164810) 1099511627776 := root129_rdn_cert (1418822164810 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418822164812 : Int)-1) * 8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 < (10334671467826486583580327768950238370103530291457956917084870745125610721274256170509848421732926087605991156794744089447683643821675888158672676905987273113303043802713065557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5127226444598230256547574617083776507118575422968956943473720615456472917609383727295856229015663916120375446587547908491990394142508711190600133323367339496471715640070111231 rfl
  have hInt119 : (10334671467826486583580327768950238370103530291457956917084870745125610721274256170509848421732926087605991156794744089447683643821675888158672676905987273113303043802713065557 : Int) * 1099511627776 ≤ (1418822164812 : Int) * 8008820083261543384143047080630136155701907632184195462742230900537439927378421317739850710144586742699688333520903964802975071544876915134372704563494912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2881593638663313127595472463546359648583332209215238519268510285080967009769037590443994481128922826579312886933356056310984677402368203943772571240127572503528284359929888768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogUp - q11EdgeS000G005082P02LogDown) / q11EdgeS000G005082P02LogDown)) + ((q11EdgeS000G005082P02LogK : Rat) * L2.hi))) = N3.frac (1418822164812) 1099511627776 := root129_rup_cert (1418822164812 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082P02LogPositive.lo = N3.frac (709411082405) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G005082P02LogPositive.hi = N3.frac (354705541203) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418822164810 : Int) * 549755813888 = (709411082405 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogK : Rat) * L2.lo))) = q11EdgeS000G005082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418822164812 : Int) * 274877906944 = (354705541203 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082P02LogY * q11EdgeS000G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P02LogY) * q11EdgeS000G005082P02LogP6) / ((1 : Rat) - (q11EdgeS000G005082P02LogY ^ 2))))) + ((q11EdgeS000G005082P02LogUp - q11EdgeS000G005082P02LogDown) / q11EdgeS000G005082P02LogDown)) + ((q11EdgeS000G005082P02LogK : Rat) * L2.hi))) = q11EdgeS000G005082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082P02LogValue : QI := ⟨((709411082405 : Rat) / 549755813888), ((354705541203 : Rat) / 274877906944)⟩
theorem q11EdgeS000G005082P02LogValue_exact : logI q11EdgeS000G005082P02LogArgument = q11EdgeS000G005082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P02LogArgument q11EdgeS000G005082P02LogK q11EdgeS000G005082P02LogPositive q11EdgeS000G005082P02LogValue q11EdgeS000G005082P02LogK_exact q11EdgeS000G005082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02LogArgument = N3.frac (22182679229848414102997395759835132962361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (22182679229848414102997395759835132962361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22182679229848414102997395759835132962360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P02LogPositive.lo = N3.frac (709411082405) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082P02LogPositive.hi = N3.frac (354705541203) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G005082P02LogValue.lo = N3.frac (709411082405) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082P02LogValue.hi = N3.frac (354705541203) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (709411082405 : Int) * 549755813888 = (709411082405 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082P02LogPositive.lo = q11EdgeS000G005082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354705541203 : Int) * 274877906944 = (354705541203 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G005082P02LogPositive.hi = q11EdgeS000G005082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P02AtanMagnitude : Rat := ((148936596043905405269 : Rat) / 754711006250000000)
def q11EdgeS000G005082P02AtanReduced : Rat := ((754711006250000000 : Rat) / 148936596043905405269)
def q11EdgeS000G005082P02AtanRatio : Rat := ((754711006250000000 : Rat) / 148936596043905405269)
def q11EdgeS000G005082P02AtanDown : Rat := ((5571589179 : Rat) / 1099511627776)
def q11EdgeS000G005082P02AtanUp : Rat := ((1392897295 : Rat) / 274877906944)
def q11EdgeS000G005082P02AtanIndex : Nat := 0
theorem q11EdgeS000G005082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P02AtanArgument = q11EdgeS000G005082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P02AtanArgument = N3.frac (148936596043905405269) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (148936596043905405269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148936596043905405269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P02AtanMagnitude = N3.frac (148936596043905405269) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148936596043905405269 : Int) * 754711006250000000 = (148936596043905405269 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082P02AtanArgument = q11EdgeS000G005082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P02AtanMagnitude = q11EdgeS000G005082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P02AtanMagnitude = N3.frac (148936596043905405269) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (148936596043905405269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148181885037655405268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (148936596043905405269 : Int) = (754711006250000000 : Int) * 1 * (148936596043905405269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P02AtanMagnitude) = N3.frac (754711006250000000) (148936596043905405269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P02AtanReduced = N3.frac (754711006250000000) (148936596043905405269) := rfl
  have hInt14 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 148936596043905405269 = (754711006250000000 : Int) * 148936596043905405269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P02AtanMagnitude) = q11EdgeS000G005082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P02AtanIndex_exact : atIdx q11EdgeS000G005082P02AtanReduced = q11EdgeS000G005082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P02AtanReduced = N3.frac (754711006250000000) (148936596043905405269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148936596043905405269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148936596043905405268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 148936596043905405269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142898907993905405268 rfl
  have hBridge13 : q11EdgeS000G005082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P02AtanIndex]
theorem q11EdgeS000G005082P02AtanRatio_exact : (q11EdgeS000G005082P02AtanReduced - (q11EdgeS000G005082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P02AtanReduced * ((q11EdgeS000G005082P02AtanIndex : Rat) / 4)) = q11EdgeS000G005082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P02AtanReduced = N3.frac (754711006250000000) (148936596043905405269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 148936596043905405269) * (148936596043905405269 : Int) = (754711006250000000 : Int) * 148936596043905405269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P02AtanReduced - ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (148936596043905405269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148936596043905405269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P02AtanReduced * ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P02AtanReduced * ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (148936596043905405269 : Int) = (754711006250000000 : Int) * 148936596043905405269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P02AtanReduced - ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P02AtanReduced * ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (148936596043905405269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P02AtanRatio = N3.frac (754711006250000000) (148936596043905405269) := rfl
  have hInt35 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148936596043905405269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 148936596043905405269 = (754711006250000000 : Int) * 148936596043905405269 := rfl
  have hBridge38 : ((q11EdgeS000G005082P02AtanReduced - ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P02AtanReduced * ((q11EdgeS000G005082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P02AtanDown_exact : rdn q11EdgeS000G005082P02AtanRatio = q11EdgeS000G005082P02AtanDown := by
  have hBridge1 : q11EdgeS000G005082P02AtanRatio = N3.frac (754711006250000000) (148936596043905405269) := rfl
  have hInt2 : 0 < (148936596043905405269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5571589179 : Int) * 148936596043905405269 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107082844703630015849 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((5571589179 : Int)+1) * 148936596043905405269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41853751340275389419 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P02AtanRatio) = N3.frac (5571589179) 1099511627776 := root129_rdn_cert (5571589179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5571589179 : Int) * 1099511627776 = (5571589179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P02AtanRatio) = q11EdgeS000G005082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P02AtanUp_exact : rup q11EdgeS000G005082P02AtanRatio = q11EdgeS000G005082P02AtanUp := by
  have hBridge1 : q11EdgeS000G005082P02AtanRatio = N3.frac (754711006250000000) (148936596043905405269) := rfl
  have hInt2 : 0 < (148936596043905405269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5571589180 : Int)-1) * 148936596043905405269 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107082844703630015848 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (5571589180 : Int) * 148936596043905405269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41853751340275389420 rfl
  have hBridge5 : (rup q11EdgeS000G005082P02AtanRatio) = N3.frac (5571589180) 1099511627776 := root129_rup_cert (5571589180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P02AtanUp = N3.frac (1392897295) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5571589180 : Int) * 274877906944 = (1392897295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P02AtanRatio) = q11EdgeS000G005082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P02AtanH0 : Rat := ((994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G005082P02AtanH1 : Rat := ((822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G005082P02AtanH2 : Rat := ((136044728752698881173307613197501344976771559141339144941755361972406353477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G005082P02AtanH3 : Rat := ((16076196942718045390751273342785186508320622597655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G005082P02AtanH4 : Rat := ((13297904632307104972721567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P02AtanP1 : Rat := ((31042605979549894041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082P02AtanP2 : Rat := ((963643386001586836531228525734327309681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082P02AtanP3 : Rat := ((29914001936446566190803345671128347985756916919436143510921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082P02AtanP4 : Rat := ((928608575384603285055965620607007451646466900307436771349348298793335276321761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082P02AtanP5 : Rat := ((28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082P02AtanP6 : Rat := ((894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082P02AtanH6_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 6 0 = q11EdgeS000G005082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P02AtanH5_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 5 1 = q11EdgeS000G005082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31042605979549894041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH6)) = q11EdgeS000G005082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P02AtanDown ^ 2) 5 0 q11EdgeS000G005082P02AtanH6 q11EdgeS000G005082P02AtanH5 q11EdgeS000G005082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec566a4921b444dd : q11EdgeS000G005082P02AtanH4 = N3.frac (13297904632307104972721567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanH4_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 4 2 = q11EdgeS000G005082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH4 = N3.frac (13297904632307104972721567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec566a4921b444dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31042605979549894041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-31042605979549894041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH5) = N3.frac (-31042605979549894041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-31042605979549894041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297904632307104972721567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH5)) = N3.frac (13297904632307104972721567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297904632307104972721567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297904632307104972721567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH5)) = q11EdgeS000G005082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P02AtanDown ^ 2) 4 1 q11EdgeS000G005082P02AtanH5 q11EdgeS000G005082P02AtanH4 q11EdgeS000G005082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a54ef8673a1da007 : q11EdgeS000G005082P02AtanH3 = N3.frac (16076196942718045390751273342785186508320622597655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanH3_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 3 3 = q11EdgeS000G005082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH3 = N3.frac (16076196942718045390751273342785186508320622597655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a54ef8673a1da007
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P02AtanH4 = N3.frac (13297904632307104972721567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec566a4921b444dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31042605979549894041 : Int) * (13297904632307104972721567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-45866845983815641322831013418101127805053583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH4) = N3.frac (-45866845983815641322831013418101127805053583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-45866845983815641322831013418101127805053583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076196942718045390751273342785186508320622597655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH4)) = N3.frac (16076196942718045390751273342785186508320622597655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076196942718045390751273342785186508320622597655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076196942718045390751273342785186508320622597655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH4)) = q11EdgeS000G005082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P02AtanDown ^ 2) 3 2 q11EdgeS000G005082P02AtanH4 q11EdgeS000G005082P02AtanH3 q11EdgeS000G005082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7a6398395739576 : q11EdgeS000G005082P02AtanH2 = N3.frac (136044728752698881173307613197501344976771559141339144941755361972406353477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanH2_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 2 4 = q11EdgeS000G005082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH2 = N3.frac (136044728752698881173307613197501344976771559141339144941755361972406353477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7a6398395739576
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P02AtanH3 = N3.frac (16076196942718045390751273342785186508320622597655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a54ef8673a1da007
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-31042605979549894041 : Int) * (16076196942718045390751273342785186508320622597655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-499047047342440921258871940676148388940183616702966721663105425073855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH3) = N3.frac (-499047047342440921258871940676148388940183616702966721663105425073855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-499047047342440921258871940676148388940183616702966721663105425073855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136044728752698881173307613197501344976771559141339144941755361972406353477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH3)) = N3.frac (136044728752698881173307613197501344976771559141339144941755361972406353477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136044728752698881173307613197501344976771559141339144941755361972406353477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136044728752698881173307613197501344976771559141339144941755361972406353477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH3)) = q11EdgeS000G005082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P02AtanDown ^ 2) 2 3 q11EdgeS000G005082P02AtanH3 q11EdgeS000G005082P02AtanH2 q11EdgeS000G005082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4e2ba0cf569d365 : q11EdgeS000G005082P02AtanH1 = N3.frac (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanH1_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 1 5 = q11EdgeS000G005082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH1 = N3.frac (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4e2ba0cf569d365
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P02AtanH2 = N3.frac (136044728752698881173307613197501344976771559141339144941755361972406353477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7a6398395739576
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-31042605979549894041 : Int) * (136044728752698881173307613197501344976771559141339144941755361972406353477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-4223182910264773686747699926075543504193709363610298610625784078883437267091131899190541930557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH2) = N3.frac (-4223182910264773686747699926075543504193709363610298610625784078883437267091131899190541930557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-4223182910264773686747699926075543504193709363610298610625784078883437267091131899190541930557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH2)) = N3.frac (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH2)) = q11EdgeS000G005082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P02AtanDown ^ 2) 1 4 q11EdgeS000G005082P02AtanH2 q11EdgeS000G005082P02AtanH1 q11EdgeS000G005082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8da62e7531781739 : q11EdgeS000G005082P02AtanH0 = N3.frac (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanH0_exact : hsum (-q11EdgeS000G005082P02AtanDown ^ 2) 0 6 = q11EdgeS000G005082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge8 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (-31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P02AtanH0 = N3.frac (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8da62e7531781739
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P02AtanH1 = N3.frac (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4e2ba0cf569d365
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-31042605979549894041 : Int) * (822342339280819587401023113775499337491528659979220485533779141659317944113745338363142831844790089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-8509216406198605945302612033037471428431159513202282452697821306053061015738630895449198444271164451351552412612319883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH1) = N3.frac (-8509216406198605945302612033037471428431159513202282452697821306053061015738630895449198444271164451351552412612319883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-8509216406198605945302612033037471428431159513202282452697821306053061015738630895449198444271164451351552412612319883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH1)) = N3.frac (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P02AtanDown ^ 2)) * q11EdgeS000G005082P02AtanH1)) = q11EdgeS000G005082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P02AtanDown ^ 2) 0 5 q11EdgeS000G005082P02AtanH1 q11EdgeS000G005082P02AtanH0 q11EdgeS000G005082P02AtanH1_exact hBridge33
theorem q11EdgeS000G005082P02AtanP0_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_936b68c0bafdebea : q11EdgeS000G005082P02AtanP1 = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanP1_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP1 = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_936b68c0bafdebea
  have hBridge2 : q11EdgeS000G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge10 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31042605979549894041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02AtanP0 * (q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31042605979549894041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (31042605979549894041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P02AtanP0 * (q11EdgeS000G005082P02AtanDown ^ 2)) = q11EdgeS000G005082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02AtanDown ^ 2) 0 q11EdgeS000G005082P02AtanP0 q11EdgeS000G005082P02AtanP1 q11EdgeS000G005082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7902faa0c5c6127 : q11EdgeS000G005082P02AtanP2 = N3.frac (963643386001586836531228525734327309681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanP2_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP2 = N3.frac (963643386001586836531228525734327309681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7902faa0c5c6127
  have hBridge2 : q11EdgeS000G005082P02AtanP1 = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_936b68c0bafdebea
  have hBridge3 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge10 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31042605979549894041 : Int) * (31042605979549894041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (963643386001586836531228525734327309681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02AtanP1 * (q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (963643386001586836531228525734327309681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963643386001586836531228525734327309681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (963643386001586836531228525734327309681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P02AtanP1 * (q11EdgeS000G005082P02AtanDown ^ 2)) = q11EdgeS000G005082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02AtanDown ^ 2) 1 q11EdgeS000G005082P02AtanP1 q11EdgeS000G005082P02AtanP2 q11EdgeS000G005082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4567827c5e80dddd : q11EdgeS000G005082P02AtanP3 = N3.frac (29914001936446566190803345671128347985756916919436143510921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanP3_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP3 = N3.frac (29914001936446566190803345671128347985756916919436143510921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4567827c5e80dddd
  have hBridge2 : q11EdgeS000G005082P02AtanP2 = N3.frac (963643386001586836531228525734327309681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7902faa0c5c6127
  have hBridge3 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge10 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (963643386001586836531228525734327309681 : Int) * (31042605979549894041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29914001936446566190803345671128347985756916919436143510921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02AtanP2 * (q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (29914001936446566190803345671128347985756916919436143510921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29914001936446566190803345671128347985756916919436143510921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29914001936446566190803345671128347985756916919436143510921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P02AtanP2 * (q11EdgeS000G005082P02AtanDown ^ 2)) = q11EdgeS000G005082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02AtanDown ^ 2) 2 q11EdgeS000G005082P02AtanP2 q11EdgeS000G005082P02AtanP3 q11EdgeS000G005082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9e5a3ce8344bfe9 : q11EdgeS000G005082P02AtanP4 = N3.frac (928608575384603285055965620607007451646466900307436771349348298793335276321761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanP4_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP4 = N3.frac (928608575384603285055965620607007451646466900307436771349348298793335276321761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9e5a3ce8344bfe9
  have hBridge2 : q11EdgeS000G005082P02AtanP3 = N3.frac (29914001936446566190803345671128347985756916919436143510921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4567827c5e80dddd
  have hBridge3 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge10 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29914001936446566190803345671128347985756916919436143510921 : Int) * (31042605979549894041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (928608575384603285055965620607007451646466900307436771349348298793335276321761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02AtanP3 * (q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (928608575384603285055965620607007451646466900307436771349348298793335276321761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928608575384603285055965620607007451646466900307436771349348298793335276321761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (928608575384603285055965620607007451646466900307436771349348298793335276321761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P02AtanP3 * (q11EdgeS000G005082P02AtanDown ^ 2)) = q11EdgeS000G005082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02AtanDown ^ 2) 3 q11EdgeS000G005082P02AtanP3 q11EdgeS000G005082P02AtanP4 q11EdgeS000G005082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bccc4b8599947da5 : q11EdgeS000G005082P02AtanP5 = N3.frac (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanP5_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP5 = N3.frac (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bccc4b8599947da5
  have hBridge2 : q11EdgeS000G005082P02AtanP4 = N3.frac (928608575384603285055965620607007451646466900307436771349348298793335276321761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9e5a3ce8344bfe9
  have hBridge3 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge10 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928608575384603285055965620607007451646466900307436771349348298793335276321761 : Int) * (31042605979549894041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02AtanP4 * (q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P02AtanP4 * (q11EdgeS000G005082P02AtanDown ^ 2)) = q11EdgeS000G005082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02AtanDown ^ 2) 4 q11EdgeS000G005082P02AtanP4 q11EdgeS000G005082P02AtanP5 q11EdgeS000G005082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ce613652da477d4 : q11EdgeS000G005082P02AtanP6 = N3.frac (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanP6_exact : (q11EdgeS000G005082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P02AtanP6 = N3.frac (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ce613652da477d4
  have hBridge2 : q11EdgeS000G005082P02AtanP5 = N3.frac (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bccc4b8599947da5
  have hBridge3 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571589179 : Int) * (5571589179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (31042605979549894041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P02AtanDown ^ 2) = (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanDown) := pow_two q11EdgeS000G005082P02AtanDown
  have hBridge10 : (q11EdgeS000G005082P02AtanDown ^ 2) = N3.frac (31042605979549894041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28826430114895394483246852353474834974050826994212221443636535946424754292837457705373443772526201 : Int) * (31042605979549894041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P02AtanP5 * (q11EdgeS000G005082P02AtanDown ^ 2)) = N3.frac (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P02AtanP5 * (q11EdgeS000G005082P02AtanDown ^ 2)) = q11EdgeS000G005082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P02AtanDown ^ 2) 5 q11EdgeS000G005082P02AtanP5 q11EdgeS000G005082P02AtanP6 q11EdgeS000G005082P02AtanP5_exact hBridge19
def q11EdgeS000G005082P02AtanSeries : QI := ⟨((6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Rat) / (385 * 2 ^ 520)), ((6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G005082P02AtanShifted : QI := ⟨((6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Rat) / (385 * 2 ^ 520)), ((6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G005082P02AtanPositive : QI := ⟨((39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821 : Rat) / (7343292236328125 * 2 ^ 520)), ((39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G005082P02AtanValue : QI := ⟨((860768642343 : Rat) / 549755813888), ((107596080293 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_c800ce5d34b62b2c : q11EdgeS000G005082P02AtanSeries.lo = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54f138aa55e41f6f : q11EdgeS000G005082P02AtanSeries.hi = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanSeries_exact : atser q11EdgeS000G005082P02AtanRatio = q11EdgeS000G005082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P02AtanRatio q11EdgeS000G005082P02AtanDown q11EdgeS000G005082P02AtanUp q11EdgeS000G005082P02AtanH0 q11EdgeS000G005082P02AtanP6 q11EdgeS000G005082P02AtanSeries
    q11EdgeS000G005082P02AtanDown_exact q11EdgeS000G005082P02AtanUp_exact q11EdgeS000G005082P02AtanH0_exact q11EdgeS000G005082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02AtanDown = N3.frac (5571589179) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P02AtanUp = N3.frac (1392897295) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G005082P02AtanH0 = N3.frac (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8da62e7531781739
  have hBridge7 : q11EdgeS000G005082P02AtanP6 = N3.frac (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ce613652da477d4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5571589179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5571589179 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5571589179 : Int) * (994157693847053608411583578609126534145508299079737850157351154446843281415468121301518011814408793938371369657095172629877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (5539038249257838765658882444832705268286888050607363064093421139419189757443273987862997150898754192589470716064880404397759665300983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanH0) = N3.frac (5539038249257838765658882444832705268286888050607363064093421139419189757443273987862997150898754192589470716064880404397759665300983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5571589179 : Int) * (894847511853728911888686276965589852032691149296115843176342784334561649771263249080505773054616553506916496446268241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4985722713899310236278448913267277374937553161667312498571772445993174403573958143737327664998131365513410453256620086486964139 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) = N3.frac (4985722713899310236278448913267277374937553161667312498571772445993174403573958143737327664998131365513410453256620086486964139) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4985722713899310236278448913267277374937553161667312498571772445993174403573958143737327664998131365513410453256620086486964139 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (383517131838408479713726839482098259610581012435947115274751726614859569505689087979794435769087028116416188712047698960535703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) / (13 : Rat)) = N3.frac (383517131838408479713726839482098259610581012435947115274751726614859569505689087979794435769087028116416188712047698960535703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((5539038249257838765658882444832705268286888050607363064093421139419189757443273987862997150898754192589470716064880404397759665300983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (383517131838408479713726839482098259610581012435947115274751726614859569505689087979794435769087028116416188712047698960535703 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanH0) - ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) / (13 : Rat))) = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((5539038249257838765658882444832705268286888050607363064093421139419189757443273987862997150898754192589470716064880404397759665300983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (383517131838408479713726839482098259610581012435947115274751726614859569505689087979794435769087028116416188712047698960535703 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (6696286355360813379751400962661756661215681304826403546003131687861884564525952198116554894359845348289994438120854805812919356715590962424667336181435216663 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanH0) + ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) / (13 : Rat))) = N3.frac (6696286355360813379751400962661756661215681304826403546003131687861884564525952198116554894359845348289994438120854805812919356715590962424667336181435216663) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1392897295 : Int) * 1099511627776 - (5571589179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082P02AtanUp - q11EdgeS000G005082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((6696286355360813379751400962661756661215681304826403546003131687861884564525952198116554894359845348289994438120854805812919356715590962424667336181435216663 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanH0) + ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P02AtanUp - q11EdgeS000G005082P02AtanDown)) = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P02AtanSeries.lo = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c800ce5d34b62b2c
  have hBridge52 : q11EdgeS000G005082P02AtanSeries.hi = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f138aa55e41f6f
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanH0) - ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) / (13 : Rat))) = q11EdgeS000G005082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanH0) + ((q11EdgeS000G005082P02AtanDown * q11EdgeS000G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P02AtanUp - q11EdgeS000G005082P02AtanDown)) = q11EdgeS000G005082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e9adfe480eb77e22 : q11EdgeS000G005082P02AtanShifted.lo = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6889fb1132478d7c : q11EdgeS000G005082P02AtanShifted.hi = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanShifted_exact : atanS q11EdgeS000G005082P02AtanReduced = q11EdgeS000G005082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P02AtanReduced q11EdgeS000G005082P02AtanRatio q11EdgeS000G005082P02AtanIndex q11EdgeS000G005082P02AtanSeries q11EdgeS000G005082P02AtanShifted
    q11EdgeS000G005082P02AtanIndex_exact q11EdgeS000G005082P02AtanRatio_exact q11EdgeS000G005082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02AtanSeries.lo = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c800ce5d34b62b2c
  have hBridge5 : q11EdgeS000G005082P02AtanSeries.hi = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54f138aa55e41f6f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P02AtanSeries.lo) = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P02AtanSeries.hi) = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P02AtanShifted.lo = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9adfe480eb77e22
  have hBridge17 : q11EdgeS000G005082P02AtanShifted.hi = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6889fb1132478d7c
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P02AtanSeries.lo) = q11EdgeS000G005082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P02AtanSeries.hi) = q11EdgeS000G005082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9feb7dc78dd94755 : q11EdgeS000G005082P02AtanPositive.lo = N3.frac (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c2d6218fc717e7c : q11EdgeS000G005082P02AtanPositive.hi = N3.frac (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P02AtanPositive_exact : atanP q11EdgeS000G005082P02AtanMagnitude = q11EdgeS000G005082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P02AtanMagnitude q11EdgeS000G005082P02AtanReduced q11EdgeS000G005082P02AtanShifted q11EdgeS000G005082P02AtanPositive
    q11EdgeS000G005082P02AtanReduced_exact q11EdgeS000G005082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02AtanMagnitude = N3.frac (148936596043905405269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (148936596043905405269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148181885037655405268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P02AtanShifted.lo = N3.frac (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9adfe480eb77e22
  have hBridge24 : q11EdgeS000G005082P02AtanShifted.hi = N3.frac (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6889fb1132478d7c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (6696286356562686571623057971743671594686050332539613830929145580942659993981720317562164658106163197969438847017388174294660906530338433061193326024356934423 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P02AtanShifted.hi) = N3.frac (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (6696286355360813379751400962366448469700106775446833879601916027961737184950272919354996064866403479770613840376413090270722345065950497116390607981822725353 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P02AtanShifted.lo) = N3.frac (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P02AtanPositive.lo = N3.frac (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9feb7dc78dd94755
  have hBridge46 : q11EdgeS000G005082P02AtanPositive.hi = N3.frac (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2d6218fc717e7c
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P02AtanShifted.hi) = q11EdgeS000G005082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P02AtanShifted.lo) = q11EdgeS000G005082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P02AtanValue_exact : atanI q11EdgeS000G005082P02AtanArgument = q11EdgeS000G005082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P02AtanArgument q11EdgeS000G005082P02AtanMagnitude q11EdgeS000G005082P02AtanPositive q11EdgeS000G005082P02AtanValue
    q11EdgeS000G005082P02AtanMagnitude_exact q11EdgeS000G005082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02AtanArgument = N3.frac (148936596043905405269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (148936596043905405269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148936596043905405269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P02AtanPositive.lo = N3.frac (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9feb7dc78dd94755
  have hBridge10 : q11EdgeS000G005082P02AtanPositive.hi = N3.frac (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2d6218fc717e7c
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1721537284686 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22153741259397617237956459639663810632339600081645832919648009173891946853877663223789508060446619914498400687525776639559860114009589997223156556961125139146262809826820096 rfl
  have hInt13 : (39464369035199826551837343678373658098262249145199327942517057626962314643430777643269342053593553999642023600044285317258024586120832201976911891858619571812050555617266821 : Int) * 1099511627776 < ((1721537284686 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3051366421402675161145101025908702839728543672885765959373334360448283378438330848811671650462842095563426780256435907211112761393727529287473105477070060853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P02AtanPositive.lo) = N3.frac (1721537284686) 1099511627776 := root129_rdn_cert (1721537284686 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1721537284688 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22153741397964162116079969874761098223442074185158926399256180247114167998455866932369640480764633639707753414070836160822971694826236162705118341140078606716909856564969471 rfl
  have hInt17 : (39464369035222750463856673221625705350452953931046202578651187361561787724362891643163927737554659416290254890113438627903883088722049247986081139132870774943527959300551547 : Int) * 1099511627776 ≤ (1721537284688 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3051366282836130283021590790811415248626069569372672479765163287226062233860127140231539230144828370354074053711376385948001180577081363805511321298116593283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G005082P02AtanPositive.hi) = N3.frac (1721537284688) 1099511627776 := root129_rup_cert (1721537284688 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P02AtanValue.lo = N3.frac (860768642343) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G005082P02AtanValue.hi = N3.frac (107596080293) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721537284686 : Int) * 549755813888 = (860768642343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P02AtanPositive.lo) = q11EdgeS000G005082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721537284688 : Int) * 68719476736 = (107596080293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P02AtanPositive.hi) = q11EdgeS000G005082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P02 : EV := ⟨⟨((-727039659799 : Rat) / 1099511627776), ((-181759914949 : Rat) / 274877906944)⟩, ⟨((709411082405 : Rat) / 1099511627776), ((354705541203 : Rat) / 549755813888)⟩, ⟨((860768642343 : Rat) / 549755813888), ((107596080293 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G005082P02AtU_exact : edge q11EdgeS000G005082P02U q11EdgeS000G005082Y = q11EdgeS000G005082P02 := by
  refine q11Edge082_exact q11EdgeS000G005082P02U q11EdgeS000G005082Y q11EdgeS000G005082P02LogArgument q11EdgeS000G005082P02AtanArgument q11EdgeS000G005082P02LogValue q11EdgeS000G005082P02AtanValue q11EdgeS000G005082P02
    q11EdgeS000G005082P02LogArgument_exact q11EdgeS000G005082P02AtanArgument_exact q11EdgeS000G005082P02LogValue_exact q11EdgeS000G005082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P02U = N3.frac (148936596043905405269) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (148936596043905405269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148936596043905405269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P02LogValue.lo = N3.frac (709411082405) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082P02LogValue.hi = N3.frac (354705541203) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (709411082405 : Int) * (1099511627776 : Int) = (709411082405 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) = N3.frac (709411082405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (354705541203 : Int) * (549755813888 : Int) = (354705541203 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) = N3.frac (354705541203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P02AtanValue.lo = N3.frac (860768642343) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G005082P02AtanValue.hi = N3.frac (107596080293) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((709411082405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390100545371 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390100545371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148936596043905405269 : Int) * (-390100545371 : Int) * (85900874542326985371450081280000 : Int) = (-58100247342427819656171676959799 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) - (1 : Rat))) = N3.frac (-58100247342427819656171676959799) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (860768642343 : Int) * (536880465889543658571563008 : Int) = (8120394602639148595546875 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.lo) = N3.frac (8120394602639148595546875) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-58100247342427819656171676959799 : Int) * 536880465889543658571563008 + (8120394602639148595546875 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (-56800984206005555880884176959799 : Int) * 85900874542326985371450081280000 * 536880465889543658571563008 := rfl
  have hBridge57 : ((q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.lo)) = N3.frac (-56800984206005555880884176959799) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((354705541203 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195050272685 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195050272685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8590087454232698537145008128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148936596043905405269 : Int) * (-195050272685 : Int) * (8590087454232698537145008128000 : Int) = (-5810024734227888306012777155453 : Int) * 78126390273907405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5810024734227888306012777155453) (8590087454232698537145008128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67110058236192957321445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (107596080293 : Int) * (67110058236192957321445376 : Int) = (1015049325331072810390625 : Int) * 15625278054781481 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.hi) = N3.frac (1015049325331072810390625) (67110058236192957321445376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8590087454232698537145008128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67110058236192957321445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8590087454232698537145008128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5810024734227888306012777155453 : Int) * 67110058236192957321445376 + (1015049325331072810390625 : Int) * 8590087454232698537145008128000) * (8590087454232698537145008128000 : Int) = (-5680098420585510986282777155453 : Int) * 8590087454232698537145008128000 * 67110058236192957321445376 := rfl
  have hBridge77 : ((q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.hi)) = N3.frac (-5680098420585510986282777155453) (8590087454232698537145008128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-727039659799 : Int) * 85900874542326985371450081280000 ≤ (-56800984206005555880884176959799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65955608785625769931465058942976 rfl
  have hInt80 : (-56800984206005555880884176959799 : Int) * 1099511627776 < ((-727039659799 : Int)+1) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19945265756701215439985022337023 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.lo))) = N3.frac (-727039659799) 1099511627776 := root129_rdn_cert (-727039659799 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8590087454232698537145008128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-727039659796 : Int)-1) * 8590087454232698537145008128000 < (-5680098420585510986282777155453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5957100590658759411924805353471 rfl
  have hInt84 : (-5680098420585510986282777155453 : Int) * 1099511627776 ≤ (-727039659796 : Int) * 8590087454232698537145008128000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2632986863573939125220202774528 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.hi))) = N3.frac (-727039659796) 1099511627776 := root129_rup_cert (-727039659796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P02.g.lo = N3.frac (-727039659799) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-727039659799 : Int) * 1099511627776 = (-727039659799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.lo))) = q11EdgeS000G005082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P02.g.hi = N3.frac (-181759914949) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-727039659796 : Int) * 274877906944 = (-181759914949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P02AtanValue.hi))) = q11EdgeS000G005082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P02.l.lo = N3.frac (709411082405) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (709411082405 : Int) * 1099511627776 = (709411082405 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.lo) = q11EdgeS000G005082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P02.l.hi = N3.frac (354705541203) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (354705541203 : Int) * 549755813888 = (354705541203 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P02LogValue.hi) = q11EdgeS000G005082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P02.a.lo = N3.frac (860768642343) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860768642343 : Int) * 549755813888 = (860768642343 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G005082P02AtanValue.lo = q11EdgeS000G005082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P02.a.hi = N3.frac (107596080293) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107596080293 : Int) * 68719476736 = (107596080293 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G005082P02AtanValue.hi = q11EdgeS000G005082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P02_exact : edge (q11EdgeS000G005082X - pinnedEdge 2) q11EdgeS000G005082Y = q11EdgeS000G005082P02 := by
  rw [q11EdgeS000G005082P02U_exact]
  exact q11EdgeS000G005082P02AtU_exact

end Li2Lean.P0.Q11Data
end
