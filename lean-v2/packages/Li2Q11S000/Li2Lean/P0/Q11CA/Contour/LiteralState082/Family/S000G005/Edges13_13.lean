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
def q11EdgeS000G005082F04U : Rat := ((539568547413442430269 : Rat) / 78126390273907405000)
def q11EdgeS000G005082F04LogArgument : Rat := ((291134786946555226795260003932736927412361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082F04AtanArgument : Rat := ((539568547413442430269 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082F04U_exact : q11EdgeS000G005082X + frequencyEdge 4 = q11EdgeS000G005082F04U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 2 + (9 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (539568547413442430269 : Int) * 78126390273907405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G005082X + frequencyEdge 4) = N3.frac (539568547413442430269) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082F04U = N3.frac (539568547413442430269) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (539568547413442430269 : Int) * 78126390273907405000 = (539568547413442430269 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X + frequencyEdge 4) = q11EdgeS000G005082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082F04LogArgument_exact : q11EdgeS000G005082F04U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082F04LogArgument := by
  have hBridge1 : q11EdgeS000G005082F04U = N3.frac (539568547413442430269) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539568547413442430269 : Int) * (539568547413442430269 : Int) * (6103732857230893568861166513834025000000 : Int) = (291134217357852271907720941432736927412361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082F04U * q11EdgeS000G005082F04U) = N3.frac (291134217357852271907720941432736927412361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04U ^ 2) = (q11EdgeS000G005082F04U * q11EdgeS000G005082F04U) := pow_two q11EdgeS000G005082F04U
  have hBridge8 : (q11EdgeS000G005082F04U ^ 2) = N3.frac (291134217357852271907720941432736927412361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((291134217357852271907720941432736927412361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (291134786946555226795260003932736927412361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082F04U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (291134786946555226795260003932736927412361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082F04LogArgument = N3.frac (291134786946555226795260003932736927412361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291134786946555226795260003932736927412361 : Int) * 6103732857230893568861166513834025000000 = (291134786946555226795260003932736927412361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082F04U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082F04AtanArgument_exact : q11EdgeS000G005082F04U / q11EdgeS000G005082Y = q11EdgeS000G005082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G005082F04U = N3.frac (539568547413442430269) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (539568547413442430269 : Int) * 15625278054781481 * (754711006250000000 : Int) = (539568547413442430269 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082F04U / q11EdgeS000G005082Y) = N3.frac (539568547413442430269) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082F04AtanArgument = N3.frac (539568547413442430269) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (539568547413442430269 : Int) * 754711006250000000 = (539568547413442430269 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082F04U / q11EdgeS000G005082Y) = q11EdgeS000G005082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082F04LogK : Int := 6
def q11EdgeS000G005082F04LogDown : Rat := ((409721204355 : Rat) / 549755813888)
def q11EdgeS000G005082F04LogUp : Rat := ((819442408711 : Rat) / 1099511627776)
def q11EdgeS000G005082F04LogY : Rat := ((-140034609533 : Rat) / 959477018243)
theorem q11EdgeS000G005082F04LogK_exact : logRed q11EdgeS000G005082F04LogArgument = q11EdgeS000G005082F04LogK := by
  have hBridge1 : q11EdgeS000G005082F04LogArgument = N3.frac (291134786946555226795260003932736927412361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (447456913095589943946768952685118661241 : Int) * 291134786946555226795260003932736927412361 + (-21342721922621647020269008222591837184187 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082F04LogArgument.num = (291134786946555226795260003932736927412361 : Int) ∧ q11EdgeS000G005082F04LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (447456913095589943946768952685118661241) (-21342721922621647020269008222591837184187) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 291134786946555226795260003932736927412361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (291134786946555226795260003932736927412361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 291134786946555226795260003932736927412361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195319451431388594203557328442688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291134786946555226795260003932736927412361 : Int) * 1 * (195319451431388594203557328442688800000000 : Int) = (291134786946555226795260003932736927412361 : Int) * 6103732857230893568861166513834025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082F04LogArgument / pow2z (5 : Int)) = N3.frac (291134786946555226795260003932736927412361) (195319451431388594203557328442688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195319451431388594203557328442688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195319451431388594203557328442688799999999 rfl
  have hInt41 : (4 : Int) * 195319451431388594203557328442688800000000 < (291134786946555226795260003932736927412361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92126555114111303571550698027455582237082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G005082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 291134786946555226795260003932736927412361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G005082F04LogDown_exact : rdn (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK) = q11EdgeS000G005082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogArgument = N3.frac (291134786946555226795260003932736927412361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390638902862777188407114656885377600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291134786946555226795260003932736927412361 : Int) * 1 * (390638902862777188407114656885377600000000 : Int) = (291134786946555226795260003932736927412361 : Int) * 6103732857230893568861166513834025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK) = N3.frac (291134786946555226795260003932736927412361) (390638902862777188407114656885377600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390638902862777188407114656885377600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819442408710 : Int) * 390638902862777188407114656885377600000000 ≤ (291134786946555226795260003932736927412361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120040261169656265932733752070902693339136 rfl
  have hInt18 : (291134786946555226795260003932736927412361 : Int) * 1099511627776 < ((819442408710 : Int)+1) * 390638902862777188407114656885377600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270598641693120922474380904814474906660863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK)) = N3.frac (819442408710) 1099511627776 := root129_rdn_cert (819442408710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F04LogDown = N3.frac (409721204355) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819442408710 : Int) * 549755813888 = (409721204355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK)) = q11EdgeS000G005082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F04LogUp_exact : rup (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK) = q11EdgeS000G005082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogArgument = N3.frac (291134786946555226795260003932736927412361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390638902862777188407114656885377600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291134786946555226795260003932736927412361 : Int) * 1 * (390638902862777188407114656885377600000000 : Int) = (291134786946555226795260003932736927412361 : Int) * 6103732857230893568861166513834025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK) = N3.frac (291134786946555226795260003932736927412361) (390638902862777188407114656885377600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390638902862777188407114656885377600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819442408711 : Int)-1) * 390638902862777188407114656885377600000000 < (291134786946555226795260003932736927412361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120040261169656265932733752070902693339135 rfl
  have hInt18 : (291134786946555226795260003932736927412361 : Int) * 1099511627776 ≤ (819442408711 : Int) * 390638902862777188407114656885377600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270598641693120922474380904814474906660864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK)) = N3.frac (819442408711) 1099511627776 := root129_rup_cert (819442408711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F04LogUp = N3.frac (819442408711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819442408711 : Int) * 1099511627776 = (819442408711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082F04LogArgument / pow2z q11EdgeS000G005082F04LogK)) = q11EdgeS000G005082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F04LogY_exact : logCoordinate q11EdgeS000G005082F04LogDown = q11EdgeS000G005082F04LogY := by
  have hBridge1 : q11EdgeS000G005082F04LogDown = N3.frac (409721204355) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409721204355 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140034609533 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082F04LogDown - (1 : Rat)) = N3.frac (-140034609533) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409721204355 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959477018243 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082F04LogDown + (1 : Rat)) = N3.frac (959477018243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140034609533 : Int) * 549755813888 * (959477018243 : Int) = (-140034609533 : Int) * 549755813888 * (959477018243 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082F04LogDown - (1 : Rat)) / (q11EdgeS000G005082F04LogDown + (1 : Rat))) = N3.frac (-140034609533) (959477018243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082F04LogDown = ((q11EdgeS000G005082F04LogDown - (1 : Rat)) / (q11EdgeS000G005082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082F04LogDown = N3.frac (-140034609533) (959477018243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt23 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140034609533 : Int) * 959477018243 = (-140034609533 : Int) * 959477018243 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082F04LogDown = q11EdgeS000G005082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082F04LogH0 : Rat := ((329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476 : Rat) / 327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255)
def q11EdgeS000G005082F04LogH1 : Rat := ((120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789 : Rat) / 355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495)
def q11EdgeS000G005082F04LogH2 : Rat := ((78435091139331536912795145465026331007612779604087452524537489748106822816 : Rat) / 386200347122990276942478818760006658708010339654580242860723491050579631255)
def q11EdgeS000G005082F04LogH3 : Rat := ((85316506346395941784835885334243675509489517743519 : Rat) / 587315607209236763474354057544618262222029121261893)
def q11EdgeS000G005082F04LogH4 : Rat := ((10303044860704797673180340 : Rat) / 91139018705111337325897851)
def q11EdgeS000G005082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F04LogP1 : Rat := ((19609691867059774478089 : Rat) / 920596148536478154807049)
def q11EdgeS000G005082F04LogP2 : Rat := ((384540015121030263882675638992556812341091921 : Rat) / 847497268700197349890842795879680032066420088401)
def q11EdgeS000G005082F04LogP3 : Rat := ((7540711207077909865029164072342930279550210134346476790826149418969 : Rat) / 780202721460586418065613775272740724662647150817333823961057557677938649)
def q11EdgeS000G005082F04LogP4 : Rat := ((147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241 : Rat) / 718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801)
def q11EdgeS000G005082F04LogP5 : Rat := ((2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449 : Rat) / 661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249)
def q11EdgeS000G005082F04LogP6 : Rat := ((56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961 : Rat) / 608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201)
theorem q11EdgeS000G005082F04LogH6_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 6 0 = q11EdgeS000G005082F04LogH6 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082F04LogH5_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 5 1 = q11EdgeS000G005082F04LogH5 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19609691867059774478089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920596148536478154807049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH6)) = q11EdgeS000G005082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 5 0 q11EdgeS000G005082F04LogH6 q11EdgeS000G005082F04LogH5 q11EdgeS000G005082F04LogH6_exact hBridge32
theorem q11EdgeS000G005082F04LogH4_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 4 2 = q11EdgeS000G005082F04LogH4 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH4 = N3.frac (10303044860704797673180340) (91139018705111337325897851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10126557633901259702877539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19609691867059774478089 : Int) * (1 : Int) * (10126557633901259702877539 : Int) = (19609691867059774478089 : Int) * 920596148536478154807049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH5) = N3.frac (19609691867059774478089) (10126557633901259702877539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10126557633901259702877539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91139018705111337325897851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10126557633901259702877539 + (19609691867059774478089 : Int) * 9) * (91139018705111337325897851 : Int) = (10303044860704797673180340 : Int) * 9 * 10126557633901259702877539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH5)) = N3.frac (10303044860704797673180340) (91139018705111337325897851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91139018705111337325897851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91139018705111337325897851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10303044860704797673180340 : Int) * 91139018705111337325897851 = (10303044860704797673180340 : Int) * 91139018705111337325897851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH5)) = q11EdgeS000G005082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 4 1 q11EdgeS000G005082F04LogH5 q11EdgeS000G005082F04LogH4 q11EdgeS000G005082F04LogH5_exact hBridge32
theorem q11EdgeS000G005082F04LogH3_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 3 3 = q11EdgeS000G005082F04LogH3 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH3 = N3.frac (85316506346395941784835885334243675509489517743519) (587315607209236763474354057544618262222029121261893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F04LogH4 = N3.frac (10303044860704797673180340) (91139018705111337325897851) := rfl
  have hInt19 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91139018705111337325897851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83902229601319537639193436792088323174575588751699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19609691867059774478089 : Int) * (10303044860704797673180340 : Int) * (83902229601319537639193436792088323174575588751699 : Int) = (202039535010914877948921220307907476416275570260 : Int) * 920596148536478154807049 * 91139018705111337325897851 := rfl
  have hBridge23 : ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH4) = N3.frac (202039535010914877948921220307907476416275570260) (83902229601319537639193436792088323174575588751699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83902229601319537639193436792088323174575588751699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587315607209236763474354057544618262222029121261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83902229601319537639193436792088323174575588751699 + (202039535010914877948921220307907476416275570260 : Int) * 7) * (587315607209236763474354057544618262222029121261893 : Int) = (85316506346395941784835885334243675509489517743519 : Int) * 7 * 83902229601319537639193436792088323174575588751699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH4)) = N3.frac (85316506346395941784835885334243675509489517743519) (587315607209236763474354057544618262222029121261893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587315607209236763474354057544618262222029121261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587315607209236763474354057544618262222029121261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85316506346395941784835885334243675509489517743519 : Int) * 587315607209236763474354057544618262222029121261893 = (85316506346395941784835885334243675509489517743519 : Int) * 587315607209236763474354057544618262222029121261893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH4)) = q11EdgeS000G005082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 3 2 q11EdgeS000G005082F04LogH4 q11EdgeS000G005082F04LogH3 q11EdgeS000G005082F04LogH4_exact hBridge32
theorem q11EdgeS000G005082F04LogH2_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 2 4 = q11EdgeS000G005082F04LogH2 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH2 = N3.frac (78435091139331536912795145465026331007612779604087452524537489748106822816) (386200347122990276942478818760006658708010339654580242860723491050579631255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F04LogH3 = N3.frac (85316506346395941784835885334243675509489517743519) (587315607209236763474354057544618262222029121261893) := rfl
  have hInt19 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587315607209236763474354057544618262222029121261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77240069424598055388495763752001331741602067930916048572144698210115926251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19609691867059774478089 : Int) * (85316506346395941784835885334243675509489517743519 : Int) * (77240069424598055388495763752001331741602067930916048572144698210115926251 : Int) = (239004342946696304859876342604999853202142334634280790478558307598179313 : Int) * 920596148536478154807049 * 587315607209236763474354057544618262222029121261893 := rfl
  have hBridge23 : ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH3) = N3.frac (239004342946696304859876342604999853202142334634280790478558307598179313) (77240069424598055388495763752001331741602067930916048572144698210115926251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77240069424598055388495763752001331741602067930916048572144698210115926251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386200347122990276942478818760006658708010339654580242860723491050579631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77240069424598055388495763752001331741602067930916048572144698210115926251 + (239004342946696304859876342604999853202142334634280790478558307598179313 : Int) * 5) * (386200347122990276942478818760006658708010339654580242860723491050579631255 : Int) = (78435091139331536912795145465026331007612779604087452524537489748106822816 : Int) * 5 * 77240069424598055388495763752001331741602067930916048572144698210115926251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH3)) = N3.frac (78435091139331536912795145465026331007612779604087452524537489748106822816) (386200347122990276942478818760006658708010339654580242860723491050579631255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386200347122990276942478818760006658708010339654580242860723491050579631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386200347122990276942478818760006658708010339654580242860723491050579631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78435091139331536912795145465026331007612779604087452524537489748106822816 : Int) * 386200347122990276942478818760006658708010339654580242860723491050579631255 = (78435091139331536912795145465026331007612779604087452524537489748106822816 : Int) * 386200347122990276942478818760006658708010339654580242860723491050579631255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH3)) = q11EdgeS000G005082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 2 3 q11EdgeS000G005082F04LogH3 q11EdgeS000G005082F04LogH2 q11EdgeS000G005082F04LogH3_exact hBridge32
theorem q11EdgeS000G005082F04LogH1_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 1 5 = q11EdgeS000G005082F04LogH1 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH1 = N3.frac (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789) (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F04LogH2 = N3.frac (78435091139331536912795145465026331007612779604087452524537489748106822816) (386200347122990276942478818760006658708010339654580242860723491050579631255) := rfl
  have hInt19 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (386200347122990276942478818760006658708010339654580242860723491050579631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19609691867059774478089 : Int) * (78435091139331536912795145465026331007612779604087452524537489748106822816 : Int) * (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) = (1538087968807041819852165943261909344227179023426159809113812342175814035937932510881646397278624 : Int) * 920596148536478154807049 * 386200347122990276942478818760006658708010339654580242860723491050579631255 := rfl
  have hBridge23 : ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH2) = N3.frac (1538087968807041819852165943261909344227179023426159809113812342175814035937932510881646397278624) (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 + (1538087968807041819852165943261909344227179023426159809113812342175814035937932510881646397278624 : Int) * 3) * (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) = (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789 : Int) * 3 * 355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH2)) = N3.frac (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789) (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789 : Int) * 355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 = (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789 : Int) * 355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH2)) = q11EdgeS000G005082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 1 4 q11EdgeS000G005082F04LogH2 q11EdgeS000G005082F04LogH1 q11EdgeS000G005082F04LogH2_exact hBridge32
theorem q11EdgeS000G005082F04LogH0_exact : hsum (q11EdgeS000G005082F04LogY ^ 2) 0 6 = q11EdgeS000G005082F04LogH0 := by
  have hBridge1 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt2 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge6 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge8 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F04LogH0 = N3.frac (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476) (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F04LogH1 = N3.frac (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789) (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495) := rfl
  have hInt19 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19609691867059774478089 : Int) * (120049605343765635421546451543716658460748680664427575832090408774495157270727239069069094428850789 : Int) * (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) = (2354135769553376622584200583686786543016455733582991908483980530647225796645023971268404566675319862552397476456530862221 : Int) * 920596148536478154807049 * 355534552124875780805082856801364247349564504923004248068929789296958029704367919674562344094716495 := rfl
  have hBridge23 : ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH1) = N3.frac (2354135769553376622584200583686786543016455733582991908483980530647225796645023971268404566675319862552397476456530862221) (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 + (2354135769553376622584200583686786543016455733582991908483980530647225796645023971268404566675319862552397476456530862221 : Int) * 1) * (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) = (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476 : Int) * 1 * 327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH1)) = N3.frac (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476) (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476 : Int) * 327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 = (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476 : Int) * 327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F04LogY ^ 2) * q11EdgeS000G005082F04LogH1)) = q11EdgeS000G005082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 0 5 q11EdgeS000G005082F04LogH1 q11EdgeS000G005082F04LogH0 q11EdgeS000G005082F04LogH1_exact hBridge32
theorem q11EdgeS000G005082F04LogP0_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F04LogP0 := by
  have hBridge1 : q11EdgeS000G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082F04LogP1_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F04LogP1 := by
  have hBridge1 : q11EdgeS000G005082F04LogP1 = N3.frac (19609691867059774478089) (920596148536478154807049) := rfl
  have hBridge2 : q11EdgeS000G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt4 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge8 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge10 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19609691867059774478089 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 1 * 920596148536478154807049 := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogP0 * (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19609691867059774478089 : Int) * 920596148536478154807049 = (19609691867059774478089 : Int) * 920596148536478154807049 := rfl
  have hBridge19 : (q11EdgeS000G005082F04LogP0 * (q11EdgeS000G005082F04LogY ^ 2)) = q11EdgeS000G005082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 0 q11EdgeS000G005082F04LogP0 q11EdgeS000G005082F04LogP1 q11EdgeS000G005082F04LogP0_exact hBridge19
theorem q11EdgeS000G005082F04LogP2_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F04LogP2 := by
  have hBridge1 : q11EdgeS000G005082F04LogP2 = N3.frac (384540015121030263882675638992556812341091921) (847497268700197349890842795879680032066420088401) := rfl
  have hBridge2 : q11EdgeS000G005082F04LogP1 = N3.frac (19609691867059774478089) (920596148536478154807049) := rfl
  have hBridge3 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt4 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge8 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge10 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge9.trans hBridge8
  have hInt11 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847497268700197349890842795879680032066420088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19609691867059774478089 : Int) * (19609691867059774478089 : Int) * (847497268700197349890842795879680032066420088401 : Int) = (384540015121030263882675638992556812341091921 : Int) * 920596148536478154807049 * 920596148536478154807049 := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogP1 * (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (384540015121030263882675638992556812341091921) (847497268700197349890842795879680032066420088401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847497268700197349890842795879680032066420088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847497268700197349890842795879680032066420088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384540015121030263882675638992556812341091921 : Int) * 847497268700197349890842795879680032066420088401 = (384540015121030263882675638992556812341091921 : Int) * 847497268700197349890842795879680032066420088401 := rfl
  have hBridge19 : (q11EdgeS000G005082F04LogP1 * (q11EdgeS000G005082F04LogY ^ 2)) = q11EdgeS000G005082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 1 q11EdgeS000G005082F04LogP1 q11EdgeS000G005082F04LogP2 q11EdgeS000G005082F04LogP1_exact hBridge19
theorem q11EdgeS000G005082F04LogP3_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F04LogP3 := by
  have hBridge1 : q11EdgeS000G005082F04LogP3 = N3.frac (7540711207077909865029164072342930279550210134346476790826149418969) (780202721460586418065613775272740724662647150817333823961057557677938649) := rfl
  have hBridge2 : q11EdgeS000G005082F04LogP2 = N3.frac (384540015121030263882675638992556812341091921) (847497268700197349890842795879680032066420088401) := rfl
  have hBridge3 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt4 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge8 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge10 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge9.trans hBridge8
  have hInt11 : (847497268700197349890842795879680032066420088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780202721460586418065613775272740724662647150817333823961057557677938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384540015121030263882675638992556812341091921 : Int) * (19609691867059774478089 : Int) * (780202721460586418065613775272740724662647150817333823961057557677938649 : Int) = (7540711207077909865029164072342930279550210134346476790826149418969 : Int) * 847497268700197349890842795879680032066420088401 * 920596148536478154807049 := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogP2 * (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (7540711207077909865029164072342930279550210134346476790826149418969) (780202721460586418065613775272740724662647150817333823961057557677938649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780202721460586418065613775272740724662647150817333823961057557677938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780202721460586418065613775272740724662647150817333823961057557677938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7540711207077909865029164072342930279550210134346476790826149418969 : Int) * 780202721460586418065613775272740724662647150817333823961057557677938649 = (7540711207077909865029164072342930279550210134346476790826149418969 : Int) * 780202721460586418065613775272740724662647150817333823961057557677938649 := rfl
  have hBridge19 : (q11EdgeS000G005082F04LogP2 * (q11EdgeS000G005082F04LogY ^ 2)) = q11EdgeS000G005082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 2 q11EdgeS000G005082F04LogP2 q11EdgeS000G005082F04LogP3 q11EdgeS000G005082F04LogP2_exact hBridge19
theorem q11EdgeS000G005082F04LogP4_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F04LogP4 := by
  have hBridge1 : q11EdgeS000G005082F04LogP4 = N3.frac (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241) (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801) := rfl
  have hBridge2 : q11EdgeS000G005082F04LogP3 = N3.frac (7540711207077909865029164072342930279550210134346476790826149418969) (780202721460586418065613775272740724662647150817333823961057557677938649) := rfl
  have hBridge3 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt4 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge8 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge10 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge9.trans hBridge8
  have hInt11 : (780202721460586418065613775272740724662647150817333823961057557677938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7540711207077909865029164072342930279550210134346476790826149418969 : Int) * (19609691867059774478089 : Int) * (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 : Int) = (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241 : Int) * 780202721460586418065613775272740724662647150817333823961057557677938649 * 920596148536478154807049 := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogP3 * (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241) (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241 : Int) * 718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 = (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241 : Int) * 718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 := rfl
  have hBridge19 : (q11EdgeS000G005082F04LogP3 * (q11EdgeS000G005082F04LogY ^ 2)) = q11EdgeS000G005082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 3 q11EdgeS000G005082F04LogP3 q11EdgeS000G005082F04LogP4 q11EdgeS000G005082F04LogP3_exact hBridge19
theorem q11EdgeS000G005082F04LogP5_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F04LogP5 := by
  have hBridge1 : q11EdgeS000G005082F04LogP5 = N3.frac (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449) (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249) := rfl
  have hBridge2 : q11EdgeS000G005082F04LogP4 = N3.frac (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241) (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801) := rfl
  have hBridge3 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt4 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge8 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge10 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge9.trans hBridge8
  have hInt11 : (718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147871023229282183992444421692174862253032040586524111965618641695350759529775402571470241 : Int) * (19609691867059774478089 : Int) * (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 : Int) = (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449 : Int) * 718251620454294506676935064245180297675887888733341915290767251104965716574480645807196654736801 * 920596148536478154807049 := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogP4 * (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449) (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449 : Int) * 661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 = (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449 : Int) * 661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 := rfl
  have hBridge19 : (q11EdgeS000G005082F04LogP4 * (q11EdgeS000G005082F04LogY ^ 2)) = q11EdgeS000G005082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 4 q11EdgeS000G005082F04LogP4 q11EdgeS000G005082F04LogP5 q11EdgeS000G005082F04LogP4_exact hBridge19
theorem q11EdgeS000G005082F04LogP6_exact : (q11EdgeS000G005082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F04LogP6 := by
  have hBridge1 : q11EdgeS000G005082F04LogP6 = N3.frac (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961) (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201) := rfl
  have hBridge2 : q11EdgeS000G005082F04LogP5 = N3.frac (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449) (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249) := rfl
  have hBridge3 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hInt4 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge8 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge10 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge9.trans hBridge8
  have hInt11 : (661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2899705201593061832922651703436814209491116884986476245095443405916265935082658141931092938914329449177170049449 : Int) * (19609691867059774478089 : Int) * (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 : Int) = (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961 : Int) * 661219675470307836932839510940646234569155239006106505301270945012150229860471524728833647996275686408774609354034510249 * 920596148536478154807049 := rfl
  have hBridge15 : (q11EdgeS000G005082F04LogP5 * (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961) (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961 : Int) * 608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 = (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961 : Int) * 608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 := rfl
  have hBridge19 : (q11EdgeS000G005082F04LogP5 * (q11EdgeS000G005082F04LogY ^ 2)) = q11EdgeS000G005082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04LogY ^ 2) 5 q11EdgeS000G005082F04LogP5 q11EdgeS000G005082F04LogP6 q11EdgeS000G005082F04LogP5_exact hBridge19
def q11EdgeS000G005082F04LogPositive : QI := ⟨((4249486896329 : Rat) / 1099511627776), ((4249486896393 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082F04LogPositive_exact : logPos q11EdgeS000G005082F04LogArgument q11EdgeS000G005082F04LogK = q11EdgeS000G005082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082F04LogArgument q11EdgeS000G005082F04LogK q11EdgeS000G005082F04LogDown q11EdgeS000G005082F04LogUp q11EdgeS000G005082F04LogY q11EdgeS000G005082F04LogH0 q11EdgeS000G005082F04LogP6 q11EdgeS000G005082F04LogPositive
    q11EdgeS000G005082F04LogDown_exact q11EdgeS000G005082F04LogUp_exact q11EdgeS000G005082F04LogY_exact q11EdgeS000G005082F04LogH0_exact q11EdgeS000G005082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04LogDown = N3.frac (409721204355) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082F04LogUp = N3.frac (819442408711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082F04LogY = N3.frac (-140034609533) (959477018243) := rfl
  have hBridge7 : q11EdgeS000G005082F04LogH0 = N3.frac (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476) (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255) := rfl
  have hBridge8 : q11EdgeS000G005082F04LogP6 = N3.frac (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961) (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409721204355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409721204354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959477018243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959477018242 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140034609533 : Int) * 1 < (0 : Int) * 959477018243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140034609532 rfl
  have hBridge16 : q11EdgeS000G005082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082F04LogY) = N3.frac (140034609533) (959477018243) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140034609533) (959477018243))
  have hInt18 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140034609533 : Int) * (329657875127355755904339758499306672654748299041605712032613098311661589577578428712041060324831784634895829106703613435476 : Int) * (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) = (-46163511822937735924844277381617927956429126574687174005829414983734872236930297676374345978051117105255186395087536700197054349992708 : Int) * 959477018243 * 327303739357802379281755557915619886111731843308022720124129117781014363780933404740772655758156464772343431630247082573255 := rfl
  have hBridge22 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0) = N3.frac (-46163511822937735924844277381617927956429126574687174005829414983734872236930297676374345978051117105255186395087536700197054349992708) (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46163511822937735924844277381617927956429126574687174005829414983734872236930297676374345978051117105255186395087536700197054349992708 : Int) * (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) = (-92327023645875471849688554763235855912858253149374348011658829967469744473860595352748691956102234210510372790175073400394108699985416 : Int) * 1 * 314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) = N3.frac (-92327023645875471849688554763235855912858253149374348011658829967469744473860595352748691956102234210510372790175073400394108699985416) (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584049287598457928351482795428629755413390673735981878086270548819342771328088992657061667663053557743790747457144614818563721490160960023065955030221301843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140034609533 : Int) * (56862325508550388433728619751385048775326851365226868250518577253128756365780232709672780324158191576313098561864011321482816297022961 : Int) * (584049287598457928351482795428629755413390673735981878086270548819342771328088992657061667663053557743790747457144614818563721490160960023065955030221301843 : Int) = (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * 959477018243 * 608716286574505394473010696512262012471580642596889988182318590658561614237703940916383272892913024864982104672937526663134627067241797807945201 := rfl
  have hBridge32 : ((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) = N3.frac (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213) (584049287598457928351482795428629755413390673735981878086270548819342771328088992657061667663053557743790747457144614818563721490160960023065955030221301843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959477018243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140034609533 : Int) * (-140034609533 : Int) * (920596148536478154807049 : Int) = (19609691867059774478089 : Int) * 959477018243 * 959477018243 := rfl
  have hBridge37 : (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) = N3.frac (19609691867059774478089) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082F04LogY ^ 2) = (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogY) := pow_two q11EdgeS000G005082F04LogY
  have hBridge39 : (q11EdgeS000G005082F04LogY ^ 2) = N3.frac (19609691867059774478089) (920596148536478154807049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920596148536478154807049 - (19609691867059774478089 : Int) * 1) * (920596148536478154807049 : Int) = (900986456669418380328960 : Int) * 1 * 920596148536478154807049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2)) = N3.frac (900986456669418380328960) (920596148536478154807049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (584049287598457928351482795428629755413390673735981878086270548819342771328088992657061667663053557743790747457144614818563721490160960023065955030221301843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920596148536478154807049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571608407215470191704294785534366959712939948635923618323664659911240738677317113520614450468737914813048689124504801530432580734885992368640289227375902720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900986456669418380328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * 920596148536478154807049 * (571608407215470191704294785534366959712939948635923618323664659911240738677317113520614450468737914813048689124504801530432580734885992368640289227375902720 : Int) = (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * 584049287598457928351482795428629755413390673735981878086270548819342771328088992657061667663053557743790747457144614818563721490160960023065955030221301843 * (900986456669418380328960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))) = N3.frac (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213) (571608407215470191704294785534366959712939948635923618323664659911240738677317113520614450468737914813048689124504801530432580734885992368640289227375902720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571608407215470191704294785534366959712939948635923618323664659911240738677317113520614450468737914813048689124504801530432580734885992368640289227375902720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * (285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 : Int) = (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * 1 * 571608407215470191704294785534366959712939948635923618323664659911240738677317113520614450468737914813048689124504801530432580734885992368640289227375902720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2)))) = N3.frac (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213) (285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G005082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G005082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819442408711 : Int) * 549755813888 - (409721204355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G005082F04LogUp - q11EdgeS000G005082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819442408710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409721204355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819442408710 : Int) = (1 : Int) * 1099511627776 * (409721204355 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082F04LogUp - q11EdgeS000G005082F04LogDown) / q11EdgeS000G005082F04LogDown) = N3.frac (1) (819442408710) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-92327023645875471849688554763235855912858253149374348011658829967469744473860595352748691956102234210510372790175073400394108699985416 : Int) * 285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 - (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * 314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965) * (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 : Int) = (-2772846596580467121434170756999734800396783133539795916897971155125460223488803849499367894448100408668865164199592835947361924978532770212767890044135492941 : Int) * 314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 * 285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) = N3.frac (-2772846596580467121434170756999734800396783133539795916897971155125460223488803849499367894448100408668865164199592835947361924978532770212767890044135492941) (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2772846596580467121434170756999734800396783133539795916897971155125460223488803849499367894448100408668865164199592835947361924978532770212767890044135492941 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880) * (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 : Int) = (3476316474165935023891443687736578220800501628266533720468576851248111753999066822994518968852141199453934753782033811364466009923169938022781822046488233446259730361603651 : Int) * 9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogK : Rat) * L2.lo)) = N3.frac (3476316474165935023891443687736578220800501628266533720468576851248111753999066822994518968852141199453934753782033811364466009923169938022781822046488233446259730361603651) (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-92327023645875471849688554763235855912858253149374348011658829967469744473860595352748691956102234210510372790175073400394108699985416 : Int) * 285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 + (7962693549728199297172666714172236841187055475379872469421803790404581100255923010388902344891977524312414528863970670048937514722779293970487213 : Int) * 314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965) * (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 : Int) = (-2772846596054929347152109603386338797261415502021450255522899572143621173322101496882476975762432853905994647594973477042339860755302894241064456642083336883 : Int) * 314040415898808270570509782679271864521479716157975732904797516765661814396483678836030428114784249346422145592155803276736515018890965 * 285804203607735095852147392767183479856469974317961809161832329955620369338658556760307225234368957406524344562252400765216290367442996184320144613687951360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) = N3.frac (-2772846596054929347152109603386338797261415502021450255522899572143621173322101496882476975762432853905994647594973477042339860755302894241064456642083336883) (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819442408710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1886307743811051632624172792263410967052701830498547940468093377707094437635146474618027686546835118883060674110865845050427516425123774816512954450340478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2772846596054929347152109603386338797261415502021450255522899572143621173322101496882476975762432853905994647594973477042339860755302894241064456642083336883 : Int) * 819442408710 + (1 : Int) * 9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880) * (1886307743811051632624172792263410967052701830498547940468093377707094437635146474618027686546835118883060674110865845050427516425123774816512954450340478976 : Int) = (-554569319208683928837939582599444341803377645615660379731053098783049164514428996227902039414035766667767245619195156225656734213208516180069702819633937751 : Int) * 9431538719055258163120863961317054835263509152492739702340466888535472188175732373090138432734175594415303370554329225252137582125618874082564772251702394880 * 819442408710 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogUp - q11EdgeS000G005082F04LogDown) / q11EdgeS000G005082F04LogDown)) = N3.frac (-554569319208683928837939582599444341803377645615660379731053098783049164514428996227902039414035766667767245619195156225656734213208516180069702819633937751) (1886307743811051632624172792263410967052701830498547940468093377707094437635146474618027686546835118883060674110865845050427516425123774816512954450340478976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1886307743811051632624172792263410967052701830498547940468093377707094437635146474618027686546835118883060674110865845050427516425123774816512954450340478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-554569319208683928837939582599444341803377645615660379731053098783049164514428996227902039414035766667767245619195156225656734213208516180069702819633937751 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1886307743811051632624172792263410967052701830498547940468093377707094437635146474618027686546835118883060674110865845050427516425123774816512954450340478976) * (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 : Int) = (3476316474217151862470722831672434528818100742611073014449584114062172998880763683278472686132240683856454911281349274276603048548488099478311244943704984299845487486839229 : Int) * 1886307743811051632624172792263410967052701830498547940468093377707094437635146474618027686546835118883060674110865845050427516425123774816512954450340478976 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogUp - q11EdgeS000G005082F04LogDown) / q11EdgeS000G005082F04LogDown)) + ((q11EdgeS000G005082F04LogK : Rat) * L2.hi)) = N3.frac (3476316474217151862470722831672434528818100742611073014449584114062172998880763683278472686132240683856454911281349274276603048548488099478311244943704984299845487486839229) (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249486896329 : Int) * 899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 ≤ (3476316474165935023891443687736578220800501628266533720468576851248111753999066822994518968852141199453934753782033811364466009923169938022781822046488233446259730361603651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445330632159042653416162121091852155857010961039280706980624836789568263814904150046985337558641912552219240176867713729087626579199436312088736846570348765679400754610176 rfl
  have hInt115 : (3476316474165935023891443687736578220800501628266533720468576851248111753999066822994518968852141199453934753782033811364466009923169938022781822046488233446259730361603651 : Int) * 1099511627776 < ((4249486896329 : Int)+1) * 899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454130991896367556537228378148742215486936368719624675398951549522484671611400893468233247716452653260397429530843432172796221813822993543502538583317651234320599245389823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogK : Rat) * L2.lo))) = N3.frac (4249486896329) 1099511627776 := root129_rdn_cert (4249486896329 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249486896393 : Int)-1) * 899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 < (3476316474217151862470722831672434528818100742611073014449584114062172998880763683278472686132240683856454911281349274276603048548488099478311244943704984299845487486839229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92757872512046199953729229802448629568679608079336381834026280361696731756083668276497891860945435081607280841818127614162245683523560990514055683539611942840055002824703 rfl
  have hInt119 : (3476316474217151862470722831672434528818100742611073014449584114062172998880763683278472686132240683856454911281349274276603048548488099478311244943704984299845487486839229 : Int) * 1099511627776 ≤ (4249486896393 : Int) * 899461624055410209953390499240594371343947329758905382379576386312052935426305043515218585275094565812616669707711145901883848393022429855591275429888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 806703751543364009999661269438145741775267721679569000545550105950356203670221375238720693414149130731009388865893018287721602709498868865077219746348388057159944997175296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogUp - q11EdgeS000G005082F04LogDown) / q11EdgeS000G005082F04LogDown)) + ((q11EdgeS000G005082F04LogK : Rat) * L2.hi))) = N3.frac (4249486896393) 1099511627776 := root129_rup_cert (4249486896393 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082F04LogPositive.lo = N3.frac (4249486896329) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G005082F04LogPositive.hi = N3.frac (4249486896393) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249486896329 : Int) * 1099511627776 = (4249486896329 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogK : Rat) * L2.lo))) = q11EdgeS000G005082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249486896393 : Int) * 1099511627776 = (4249486896393 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082F04LogY * q11EdgeS000G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F04LogY) * q11EdgeS000G005082F04LogP6) / ((1 : Rat) - (q11EdgeS000G005082F04LogY ^ 2))))) + ((q11EdgeS000G005082F04LogUp - q11EdgeS000G005082F04LogDown) / q11EdgeS000G005082F04LogDown)) + ((q11EdgeS000G005082F04LogK : Rat) * L2.hi))) = q11EdgeS000G005082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082F04LogValue : QI := ⟨((4249486896329 : Rat) / 1099511627776), ((4249486896393 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082F04LogValue_exact : logI q11EdgeS000G005082F04LogArgument = q11EdgeS000G005082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082F04LogArgument q11EdgeS000G005082F04LogK q11EdgeS000G005082F04LogPositive q11EdgeS000G005082F04LogValue q11EdgeS000G005082F04LogK_exact q11EdgeS000G005082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04LogArgument = N3.frac (291134786946555226795260003932736927412361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (291134786946555226795260003932736927412361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291134786946555226795260003932736927412360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F04LogPositive.lo = N3.frac (4249486896329) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082F04LogPositive.hi = N3.frac (4249486896393) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082F04LogValue.lo = N3.frac (4249486896329) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082F04LogValue.hi = N3.frac (4249486896393) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249486896329 : Int) * 1099511627776 = (4249486896329 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082F04LogPositive.lo = q11EdgeS000G005082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249486896393 : Int) * 1099511627776 = (4249486896393 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082F04LogPositive.hi = q11EdgeS000G005082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082F04AtanMagnitude : Rat := ((539568547413442430269 : Rat) / 754711006250000000)
def q11EdgeS000G005082F04AtanReduced : Rat := ((754711006250000000 : Rat) / 539568547413442430269)
def q11EdgeS000G005082F04AtanRatio : Rat := ((754711006250000000 : Rat) / 539568547413442430269)
def q11EdgeS000G005082F04AtanDown : Rat := ((1537920493 : Rat) / 1099511627776)
def q11EdgeS000G005082F04AtanUp : Rat := ((768960247 : Rat) / 549755813888)
def q11EdgeS000G005082F04AtanIndex : Nat := 0
theorem q11EdgeS000G005082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082F04AtanArgument = q11EdgeS000G005082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082F04AtanArgument = N3.frac (539568547413442430269) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (539568547413442430269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539568547413442430269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082F04AtanMagnitude = N3.frac (539568547413442430269) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (539568547413442430269 : Int) * 754711006250000000 = (539568547413442430269 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082F04AtanArgument = q11EdgeS000G005082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082F04AtanMagnitude = q11EdgeS000G005082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G005082F04AtanMagnitude = N3.frac (539568547413442430269) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (539568547413442430269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538813836407192430268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (539568547413442430269 : Int) = (754711006250000000 : Int) * 1 * (539568547413442430269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082F04AtanMagnitude) = N3.frac (754711006250000000) (539568547413442430269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082F04AtanReduced = N3.frac (754711006250000000) (539568547413442430269) := rfl
  have hInt14 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 539568547413442430269 = (754711006250000000 : Int) * 539568547413442430269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082F04AtanMagnitude) = q11EdgeS000G005082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082F04AtanIndex_exact : atIdx q11EdgeS000G005082F04AtanReduced = q11EdgeS000G005082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G005082F04AtanReduced = N3.frac (754711006250000000) (539568547413442430269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (539568547413442430269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539568547413442430268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 539568547413442430269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533530859363442430268 rfl
  have hBridge13 : q11EdgeS000G005082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082F04AtanIndex]
theorem q11EdgeS000G005082F04AtanRatio_exact : (q11EdgeS000G005082F04AtanReduced - (q11EdgeS000G005082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082F04AtanReduced * ((q11EdgeS000G005082F04AtanIndex : Rat) / 4)) = q11EdgeS000G005082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G005082F04AtanReduced = N3.frac (754711006250000000) (539568547413442430269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 539568547413442430269) * (539568547413442430269 : Int) = (754711006250000000 : Int) * 539568547413442430269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082F04AtanReduced - ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (539568547413442430269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 539568547413442430269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082F04AtanReduced * ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082F04AtanReduced * ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (539568547413442430269 : Int) = (754711006250000000 : Int) * 539568547413442430269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F04AtanReduced - ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F04AtanReduced * ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (539568547413442430269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082F04AtanRatio = N3.frac (754711006250000000) (539568547413442430269) := rfl
  have hInt35 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (539568547413442430269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 539568547413442430269 = (754711006250000000 : Int) * 539568547413442430269 := rfl
  have hBridge38 : ((q11EdgeS000G005082F04AtanReduced - ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F04AtanReduced * ((q11EdgeS000G005082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082F04AtanDown_exact : rdn q11EdgeS000G005082F04AtanRatio = q11EdgeS000G005082F04AtanDown := by
  have hBridge1 : q11EdgeS000G005082F04AtanRatio = N3.frac (754711006250000000) (539568547413442430269) := rfl
  have hInt2 : 0 < (539568547413442430269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1537920493 : Int) * 539568547413442430269 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 537025152413581397383 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((1537920493 : Int)+1) * 539568547413442430269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2543394999861032885 rfl
  have hBridge5 : (rdn q11EdgeS000G005082F04AtanRatio) = N3.frac (1537920493) 1099511627776 := root129_rdn_cert (1537920493 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1537920493 : Int) * 1099511627776 = (1537920493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082F04AtanRatio) = q11EdgeS000G005082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082F04AtanUp_exact : rup q11EdgeS000G005082F04AtanRatio = q11EdgeS000G005082F04AtanUp := by
  have hBridge1 : q11EdgeS000G005082F04AtanRatio = N3.frac (754711006250000000) (539568547413442430269) := rfl
  have hInt2 : 0 < (539568547413442430269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1537920494 : Int)-1) * 539568547413442430269 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537025152413581397382 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (1537920494 : Int) * 539568547413442430269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2543394999861032886 rfl
  have hBridge5 : (rup q11EdgeS000G005082F04AtanRatio) = N3.frac (1537920494) 1099511627776 := root129_rup_cert (1537920494 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F04AtanUp = N3.frac (768960247) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1537920494 : Int) * 549755813888 = (768960247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082F04AtanRatio) = q11EdgeS000G005082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082F04AtanH0 : Rat := ((8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G005082F04AtanH1 : Rat := ((2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G005082F04AtanH2 : Rat := ((1224423304806309231920538591701087280064721718947454380303868298202181709213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G005082F04AtanH3 : Rat := ((144688441926109852194616425676037759595919276289839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G005082F04AtanH4 : Rat := ((13298162728965935817500495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F04AtanP1 : Rat := ((2365199442789363049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082F04AtanP2 : Rat := ((5594168404171113450683531339126576401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082F04AtanP3 : Rat := ((13231323992415377834211357273048154702955575586824806649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082F04AtanP4 : Rat := ((31294720134226382134655726253976230630041820048895557694738683463290112801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082F04AtanP5 : Rat := ((74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082F04AtanP6 : Rat := ((175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082F04AtanH6_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 6 0 = q11EdgeS000G005082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082F04AtanH5_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 5 1 = q11EdgeS000G005082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2365199442789363049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH6)) = q11EdgeS000G005082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F04AtanDown ^ 2) 5 0 q11EdgeS000G005082F04AtanH6 q11EdgeS000G005082F04AtanH5 q11EdgeS000G005082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23fc70e3b1a21162 : q11EdgeS000G005082F04AtanH4 = N3.frac (13298162728965935817500495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanH4_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 4 2 = q11EdgeS000G005082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH4 = N3.frac (13298162728965935817500495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23fc70e3b1a21162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2365199442789363049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2365199442789363049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH5) = N3.frac (-2365199442789363049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2365199442789363049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298162728965935817500495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH5)) = N3.frac (13298162728965935817500495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298162728965935817500495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298162728965935817500495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH5)) = q11EdgeS000G005082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F04AtanDown ^ 2) 4 1 q11EdgeS000G005082F04AtanH5 q11EdgeS000G005082F04AtanH4 q11EdgeS000G005082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b97d32ae8dbcdd64 : q11EdgeS000G005082F04AtanH3 = N3.frac (144688441926109852194616425676037759595919276289839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanH3_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 3 3 = q11EdgeS000G005082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH3 = N3.frac (144688441926109852194616425676037759595919276289839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b97d32ae8dbcdd64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F04AtanH4 = N3.frac (13298162728965935817500495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23fc70e3b1a21162
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2365199442789363049 : Int) * (13298162728965935817500495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-31452807076672506910394696322764288292209255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH4) = N3.frac (-31452807076672506910394696322764288292209255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-31452807076672506910394696322764288292209255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688441926109852194616425676037759595919276289839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH4)) = N3.frac (144688441926109852194616425676037759595919276289839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688441926109852194616425676037759595919276289839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688441926109852194616425676037759595919276289839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH4)) = q11EdgeS000G005082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F04AtanDown ^ 2) 3 2 q11EdgeS000G005082F04AtanH4 q11EdgeS000G005082F04AtanH3 q11EdgeS000G005082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c7ed96393527561 : q11EdgeS000G005082F04AtanH2 = N3.frac (1224423304806309231920538591701087280064721718947454380303868298202181709213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanH2_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 2 4 = q11EdgeS000G005082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH2 = N3.frac (1224423304806309231920538591701087280064721718947454380303868298202181709213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c7ed96393527561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F04AtanH3 = N3.frac (144688441926109852194616425676037759595919276289839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b97d32ae8dbcdd64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2365199442789363049 : Int) * (144688441926109852194616425676037759595919276289839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-342217022221696137315262751050280744924317469911534880959858720759111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH3) = N3.frac (-342217022221696137315262751050280744924317469911534880959858720759111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-342217022221696137315262751050280744924317469911534880959858720759111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423304806309231920538591701087280064721718947454380303868298202181709213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH3)) = N3.frac (1224423304806309231920538591701087280064721718947454380303868298202181709213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423304806309231920538591701087280064721718947454380303868298202181709213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423304806309231920538591701087280064721718947454380303868298202181709213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH3)) = q11EdgeS000G005082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F04AtanDown ^ 2) 2 3 q11EdgeS000G005082F04AtanH3 q11EdgeS000G005082F04AtanH2 q11EdgeS000G005082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d0e3581fb191c36 : q11EdgeS000G005082F04AtanH1 = N3.frac (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanH1_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 1 5 = q11EdgeS000G005082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH1 = N3.frac (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d0e3581fb191c36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F04AtanH2 = N3.frac (1224423304806309231920538591701087280064721718947454380303868298202181709213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c7ed96393527561
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2365199442789363049 : Int) * (1224423304806309231920538591701087280064721718947454380303868298202181709213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2896005318266193026566471075176521934069713885546805581020048749774356808176509231582405070437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH2) = N3.frac (-2896005318266193026566471075176521934069713885546805581020048749774356808176509231582405070437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2896005318266193026566471075176521934069713885546805581020048749774356808176509231582405070437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH2)) = N3.frac (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH2)) = q11EdgeS000G005082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F04AtanDown ^ 2) 1 4 q11EdgeS000G005082F04AtanH2 q11EdgeS000G005082F04AtanH1 q11EdgeS000G005082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac3f6adf117a880b : q11EdgeS000G005082F04AtanH0 = N3.frac (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanH0_exact : hsum (-q11EdgeS000G005082F04AtanDown ^ 2) 0 6 = q11EdgeS000G005082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge8 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (-2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F04AtanH0 = N3.frac (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac3f6adf117a880b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F04AtanH1 = N3.frac (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d0e3581fb191c36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2365199442789363049 : Int) * (2467062130483332878973223504154757515844189653608048402483252036985914008919831658767289628006674843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5835093976345917801038481249996368852718047088218364722168682070148206175107830714183099350745050233168462252422076307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH1) = N3.frac (-5835093976345917801038481249996368852718047088218364722168682070148206175107830714183099350745050233168462252422076307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5835093976345917801038481249996368852718047088218364722168682070148206175107830714183099350745050233168462252422076307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH1)) = N3.frac (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F04AtanDown ^ 2)) * q11EdgeS000G005082F04AtanH1)) = q11EdgeS000G005082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F04AtanDown ^ 2) 0 5 q11EdgeS000G005082F04AtanH1 q11EdgeS000G005082F04AtanH0 q11EdgeS000G005082F04AtanH1_exact hBridge33
theorem q11EdgeS000G005082F04AtanP0_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5fd17b425e08f26c : q11EdgeS000G005082F04AtanP1 = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanP1_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP1 = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fd17b425e08f26c
  have hBridge2 : q11EdgeS000G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge10 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2365199442789363049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04AtanP0 * (q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2365199442789363049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2365199442789363049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F04AtanP0 * (q11EdgeS000G005082F04AtanDown ^ 2)) = q11EdgeS000G005082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04AtanDown ^ 2) 0 q11EdgeS000G005082F04AtanP0 q11EdgeS000G005082F04AtanP1 q11EdgeS000G005082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a2618df3b938bbb : q11EdgeS000G005082F04AtanP2 = N3.frac (5594168404171113450683531339126576401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanP2_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP2 = N3.frac (5594168404171113450683531339126576401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a2618df3b938bbb
  have hBridge2 : q11EdgeS000G005082F04AtanP1 = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fd17b425e08f26c
  have hBridge3 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge10 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2365199442789363049 : Int) * (2365199442789363049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5594168404171113450683531339126576401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04AtanP1 * (q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (5594168404171113450683531339126576401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5594168404171113450683531339126576401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5594168404171113450683531339126576401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F04AtanP1 * (q11EdgeS000G005082F04AtanDown ^ 2)) = q11EdgeS000G005082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04AtanDown ^ 2) 1 q11EdgeS000G005082F04AtanP1 q11EdgeS000G005082F04AtanP2 q11EdgeS000G005082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f4c583d6dd233a9e : q11EdgeS000G005082F04AtanP3 = N3.frac (13231323992415377834211357273048154702955575586824806649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanP3_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP3 = N3.frac (13231323992415377834211357273048154702955575586824806649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4c583d6dd233a9e
  have hBridge2 : q11EdgeS000G005082F04AtanP2 = N3.frac (5594168404171113450683531339126576401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a2618df3b938bbb
  have hBridge3 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge10 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5594168404171113450683531339126576401 : Int) * (2365199442789363049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13231323992415377834211357273048154702955575586824806649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04AtanP2 * (q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (13231323992415377834211357273048154702955575586824806649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13231323992415377834211357273048154702955575586824806649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13231323992415377834211357273048154702955575586824806649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F04AtanP2 * (q11EdgeS000G005082F04AtanDown ^ 2)) = q11EdgeS000G005082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04AtanDown ^ 2) 2 q11EdgeS000G005082F04AtanP2 q11EdgeS000G005082F04AtanP3 q11EdgeS000G005082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c729e76dbabd45a : q11EdgeS000G005082F04AtanP4 = N3.frac (31294720134226382134655726253976230630041820048895557694738683463290112801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanP4_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP4 = N3.frac (31294720134226382134655726253976230630041820048895557694738683463290112801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c729e76dbabd45a
  have hBridge2 : q11EdgeS000G005082F04AtanP3 = N3.frac (13231323992415377834211357273048154702955575586824806649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4c583d6dd233a9e
  have hBridge3 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge10 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13231323992415377834211357273048154702955575586824806649 : Int) * (2365199442789363049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31294720134226382134655726253976230630041820048895557694738683463290112801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04AtanP3 * (q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (31294720134226382134655726253976230630041820048895557694738683463290112801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31294720134226382134655726253976230630041820048895557694738683463290112801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31294720134226382134655726253976230630041820048895557694738683463290112801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F04AtanP3 * (q11EdgeS000G005082F04AtanDown ^ 2)) = q11EdgeS000G005082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04AtanDown ^ 2) 3 q11EdgeS000G005082F04AtanP3 q11EdgeS000G005082F04AtanP4 q11EdgeS000G005082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3321a36e22320d49 : q11EdgeS000G005082F04AtanP5 = N3.frac (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanP5_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP5 = N3.frac (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3321a36e22320d49
  have hBridge2 : q11EdgeS000G005082F04AtanP4 = N3.frac (31294720134226382134655726253976230630041820048895557694738683463290112801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c729e76dbabd45a
  have hBridge3 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge10 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31294720134226382134655726253976230630041820048895557694738683463290112801 : Int) * (2365199442789363049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04AtanP4 * (q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F04AtanP4 * (q11EdgeS000G005082F04AtanDown ^ 2)) = q11EdgeS000G005082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04AtanDown ^ 2) 4 q11EdgeS000G005082F04AtanP4 q11EdgeS000G005082F04AtanP5 q11EdgeS000G005082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ccfb66a0b8af5847 : q11EdgeS000G005082F04AtanP6 = N3.frac (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanP6_exact : (q11EdgeS000G005082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G005082F04AtanP6 = N3.frac (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ccfb66a0b8af5847
  have hBridge2 : q11EdgeS000G005082F04AtanP5 = N3.frac (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3321a36e22320d49
  have hBridge3 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1537920493 : Int) * (1537920493 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2365199442789363049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F04AtanDown ^ 2) = (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanDown) := pow_two q11EdgeS000G005082F04AtanDown
  have hBridge10 : (q11EdgeS000G005082F04AtanDown ^ 2) = N3.frac (2365199442789363049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74018254623721299829321118856060303608586246999969187847180266967662740717870820054151290249 : Int) * (2365199442789363049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F04AtanP5 * (q11EdgeS000G005082F04AtanDown ^ 2)) = N3.frac (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F04AtanP5 * (q11EdgeS000G005082F04AtanDown ^ 2)) = q11EdgeS000G005082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F04AtanDown ^ 2) 5 q11EdgeS000G005082F04AtanP5 q11EdgeS000G005082F04AtanP6 q11EdgeS000G005082F04AtanP5_exact hBridge19
def q11EdgeS000G005082F04AtanSeries : QI := ⟨((216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Rat) / (45045 * 2 ^ 520)), ((216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G005082F04AtanShifted : QI := ⟨((216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Rat) / (45045 * 2 ^ 520)), ((216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G005082F04AtanPositive : QI := ⟨((4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G005082F04AtanValue : QI := ⟨((1725570906687 : Rat) / 1099511627776), ((1725570906689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ed0c36bb7641b09a : q11EdgeS000G005082F04AtanSeries.lo = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be6781e5741001f5 : q11EdgeS000G005082F04AtanSeries.hi = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanSeries_exact : atser q11EdgeS000G005082F04AtanRatio = q11EdgeS000G005082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082F04AtanRatio q11EdgeS000G005082F04AtanDown q11EdgeS000G005082F04AtanUp q11EdgeS000G005082F04AtanH0 q11EdgeS000G005082F04AtanP6 q11EdgeS000G005082F04AtanSeries
    q11EdgeS000G005082F04AtanDown_exact q11EdgeS000G005082F04AtanUp_exact q11EdgeS000G005082F04AtanH0_exact q11EdgeS000G005082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04AtanDown = N3.frac (1537920493) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082F04AtanUp = N3.frac (768960247) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082F04AtanH0 = N3.frac (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac3f6adf117a880b
  have hBridge7 : q11EdgeS000G005082F04AtanP6 = N3.frac (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ccfb66a0b8af5847
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1537920493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537920493 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1537920493 : Int) * (8947489992477161917239958892509186148183577854106171253593512501731273862082179631561006966016326840875171322423317642471533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (13760528220343043147002502779267461568043259107890844968668962768264224051491439705484862192752263621167876031640730623405417769825769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanH0) = N3.frac (13760528220343043147002502779267461568043259107890844968668962768264224051491439705484862192752263621167876031640730623405417769825769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1537920493 : Int) * (175067934592266813471263998516685606393689931197540639624706729730430907976326988436916000786590048636234609201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) = N3.frac (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) / (13 : Rat)) = N3.frac (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((13760528220343043147002502779267461568043259107890844968668962768264224051491439705484862192752263621167876031640730623405417769825769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanH0) - ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) / (13 : Rat))) = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((13760528220343043147002502779267461568043259107890844968668962768264224051491439705484862192752263621167876031640730623405417769825769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (269240564276630731761265369931932396510987571076457780879164308767442059097390434386107155329300955387531907846064256093 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (216260952142409824013426756851211209538398478603032401131667288920078914848373133333368844980988269567845576316190357505271991399958157537175028390933394603717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanH0) + ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) / (13 : Rat))) = N3.frac (216260952142409824013426756851211209538398478603032401131667288920078914848373133333368844980988269567845576316190357505271991399958157537175028390933394603717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((768960247 : Int) * 1099511627776 - (1537920493 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082F04AtanUp - q11EdgeS000G005082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((216260952142409824013426756851211209538398478603032401131667288920078914848373133333368844980988269567845576316190357505271991399958157537175028390933394603717 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanH0) + ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F04AtanUp - q11EdgeS000G005082F04AtanDown)) = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082F04AtanSeries.lo = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed0c36bb7641b09a
  have hBridge52 : q11EdgeS000G005082F04AtanSeries.hi = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be6781e5741001f5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanH0) - ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) / (13 : Rat))) = q11EdgeS000G005082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanH0) + ((q11EdgeS000G005082F04AtanDown * q11EdgeS000G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F04AtanUp - q11EdgeS000G005082F04AtanDown)) = q11EdgeS000G005082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a28f8cdef2d1f6f3 : q11EdgeS000G005082F04AtanShifted.lo = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_597790f9839d9231 : q11EdgeS000G005082F04AtanShifted.hi = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanShifted_exact : atanS q11EdgeS000G005082F04AtanReduced = q11EdgeS000G005082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082F04AtanReduced q11EdgeS000G005082F04AtanRatio q11EdgeS000G005082F04AtanIndex q11EdgeS000G005082F04AtanSeries q11EdgeS000G005082F04AtanShifted
    q11EdgeS000G005082F04AtanIndex_exact q11EdgeS000G005082F04AtanRatio_exact q11EdgeS000G005082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04AtanSeries.lo = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed0c36bb7641b09a
  have hBridge5 : q11EdgeS000G005082F04AtanSeries.hi = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be6781e5741001f5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082F04AtanSeries.lo) = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082F04AtanSeries.hi) = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082F04AtanShifted.lo = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a28f8cdef2d1f6f3
  have hBridge17 : q11EdgeS000G005082F04AtanShifted.hi = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_597790f9839d9231
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082F04AtanSeries.lo) = q11EdgeS000G005082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082F04AtanSeries.hi) = q11EdgeS000G005082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_02272209135bddae : q11EdgeS000G005082F04AtanPositive.lo = N3.frac (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91e9bf4026f8c4a7 : q11EdgeS000G005082F04AtanPositive.hi = N3.frac (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F04AtanPositive_exact : atanP q11EdgeS000G005082F04AtanMagnitude = q11EdgeS000G005082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082F04AtanMagnitude q11EdgeS000G005082F04AtanReduced q11EdgeS000G005082F04AtanShifted q11EdgeS000G005082F04AtanPositive
    q11EdgeS000G005082F04AtanReduced_exact q11EdgeS000G005082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04AtanMagnitude = N3.frac (539568547413442430269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (539568547413442430269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538813836407192430268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082F04AtanShifted.lo = N3.frac (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a28f8cdef2d1f6f3
  have hBridge24 : q11EdgeS000G005082F04AtanShifted.hi = N3.frac (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_597790f9839d9231
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (216260952283028987462410626913795256754431654845478004468010914410529640094698003308505187339307457980340572157084761617635752728283611601648569202555235581637 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F04AtanShifted.hi) = N3.frac (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (216260952142409824013426756851211207672561368165981430026098275291787407027229265773516423488379609809472106771274647209549404967902536701578907017708099879227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F04AtanShifted.lo) = N3.frac (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082F04AtanPositive.lo = N3.frac (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02272209135bddae
  have hBridge46 : q11EdgeS000G005082F04AtanPositive.hi = N3.frac (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91e9bf4026f8c4a7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F04AtanShifted.hi) = q11EdgeS000G005082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F04AtanShifted.lo) = q11EdgeS000G005082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082F04AtanValue_exact : atanI q11EdgeS000G005082F04AtanArgument = q11EdgeS000G005082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082F04AtanArgument q11EdgeS000G005082F04AtanMagnitude q11EdgeS000G005082F04AtanPositive q11EdgeS000G005082F04AtanValue
    q11EdgeS000G005082F04AtanMagnitude_exact q11EdgeS000G005082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04AtanArgument = N3.frac (539568547413442430269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (539568547413442430269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539568547413442430269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F04AtanPositive.lo = N3.frac (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02272209135bddae
  have hBridge10 : q11EdgeS000G005082F04AtanPositive.hi = N3.frac (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91e9bf4026f8c4a7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725570906687 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2272569710128033509140315238901697159849850431750714880900047579710546622210898468856957841643036750581255153545863865118063465652465185448390636744190080960112748749737951232 rfl
  have hInt13 : (4628149745375421739596766374443284707393225436557185367949855451494600914203054031325315679832730547652141491371501222641475092803397308447539212777327083609015492094622561807 : Int) * 1099511627776 < ((1725570906687 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 676427888525600701554567358970286916382122387529482187945449613807260314970072837637380184533370304595978660184655002854140360769722965153353033761078757439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G005082F04AtanPositive.lo) = N3.frac (1725570906687) 1099511627776 := root129_rdn_cert (1725570906687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725570906689 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2272569726340319259156177763127194004419877839933418097098822280853704445083712628945403891420656151055826963152270994488602456784579264306991627924037691065878453218101428223 rfl
  have hInt17 : (4628149745378103837303027931003115226794971606418331340547390907615208866578139914538979176719771570722296066965827206937901238903001995433046702211730793521387194150762187249 : Int) * 1099511627776 ≤ (1725570906689 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 676427872313314951538704834744790071812094979346778971746674912664102492097258677548934134755750904121406850578247873483601369637608886294752042581231147334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G005082F04AtanPositive.hi) = N3.frac (1725570906689) 1099511627776 := root129_rup_cert (1725570906689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082F04AtanValue.lo = N3.frac (1725570906687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082F04AtanValue.hi = N3.frac (1725570906689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725570906687 : Int) * 1099511627776 = (1725570906687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082F04AtanPositive.lo) = q11EdgeS000G005082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725570906689 : Int) * 1099511627776 = (1725570906689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082F04AtanPositive.hi) = q11EdgeS000G005082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082F04 : EV := ⟨⟨((3548641819367 : Rat) / 549755813888), ((1774320909739 : Rat) / 274877906944)⟩, ⟨((4249486896329 : Rat) / 2199023255552), ((4249486896393 : Rat) / 2199023255552)⟩, ⟨((1725570906687 : Rat) / 1099511627776), ((1725570906689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082F04AtU_exact : edge q11EdgeS000G005082F04U q11EdgeS000G005082Y = q11EdgeS000G005082F04 := by
  refine q11Edge082_exact q11EdgeS000G005082F04U q11EdgeS000G005082Y q11EdgeS000G005082F04LogArgument q11EdgeS000G005082F04AtanArgument q11EdgeS000G005082F04LogValue q11EdgeS000G005082F04AtanValue q11EdgeS000G005082F04
    q11EdgeS000G005082F04LogArgument_exact q11EdgeS000G005082F04AtanArgument_exact q11EdgeS000G005082F04LogValue_exact q11EdgeS000G005082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F04U = N3.frac (539568547413442430269) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (539568547413442430269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539568547413442430269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082F04LogValue.lo = N3.frac (4249486896329) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082F04LogValue.hi = N3.frac (4249486896393) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249486896329 : Int) * (2199023255552 : Int) = (4249486896329 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) = N3.frac (4249486896329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249486896393 : Int) * (2199023255552 : Int) = (4249486896393 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) = N3.frac (4249486896393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082F04AtanValue.lo = N3.frac (1725570906687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082F04AtanValue.hi = N3.frac (1725570906689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249486896329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050463640777 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050463640777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (539568547413442430269 : Int) * (2050463640777 : Int) * (171801749084653970742900162560000 : Int) = (1106365688178124511840064687479013 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) - (1 : Rat))) = N3.frac (1106365688178124511840064687479013) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1725570906687 : Int) * (1073760931779087317143126016 : Int) = (16278841941768382797421875 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.lo) = N3.frac (16278841941768382797421875) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1106365688178124511840064687479013 : Int) * 1073760931779087317143126016 + (16278841941768382797421875 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (1108970302888807453087652187479013 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.lo)) = N3.frac (1108970302888807453087652187479013) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249486896393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050463640841 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050463640841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (539568547413442430269 : Int) * (2050463640841 : Int) * (171801749084653970742900162560000 : Int) = (1106365688212656898874525003016229 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) - (1 : Rat))) = N3.frac (1106365688212656898874525003016229) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1725570906689 : Int) * (1073760931779087317143126016 : Int) = (16278841941787250572578125 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.hi) = N3.frac (16278841941787250572578125) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1106365688212656898874525003016229 : Int) * 1073760931779087317143126016 + (16278841941787250572578125 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (1108970302923342858966137503016229 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.hi)) = N3.frac (1108970302923342858966137503016229) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7097283638734 : Int) * 171801749084653970742900162560000 ≤ (1108970302888807453087652187479013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117850602393170931259796868825088 rfl
  have hInt80 : (1108970302888807453087652187479013 : Int) * 1099511627776 < ((7097283638734 : Int)+1) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53951146691483039483103293734911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.lo))) = N3.frac (7097283638734) 1099511627776 := root129_rdn_cert (7097283638734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7097283638956 : Int)-1) * 171801749084653970742900162560000 < (1108970302923342858966137503016229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121744388042871940716209010376703 rfl
  have hInt84 : (1108970302923342858966137503016229 : Int) * 1099511627776 ≤ (7097283638956 : Int) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50057361041782030026691152183296 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.hi))) = N3.frac (7097283638956) 1099511627776 := root129_rup_cert (7097283638956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082F04.g.lo = N3.frac (3548641819367) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7097283638734 : Int) * 549755813888 = (3548641819367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.lo))) = q11EdgeS000G005082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082F04.g.hi = N3.frac (1774320909739) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7097283638956 : Int) * 274877906944 = (1774320909739 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F04AtanValue.hi))) = q11EdgeS000G005082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082F04.l.lo = N3.frac (4249486896329) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249486896329 : Int) * 2199023255552 = (4249486896329 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.lo) = q11EdgeS000G005082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082F04.l.hi = N3.frac (4249486896393) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249486896393 : Int) * 2199023255552 = (4249486896393 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F04LogValue.hi) = q11EdgeS000G005082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082F04.a.lo = N3.frac (1725570906687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725570906687 : Int) * 1099511627776 = (1725570906687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082F04AtanValue.lo = q11EdgeS000G005082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082F04.a.hi = N3.frac (1725570906689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725570906689 : Int) * 1099511627776 = (1725570906689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082F04AtanValue.hi = q11EdgeS000G005082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082F04_exact : edge (q11EdgeS000G005082X + frequencyEdge 4) q11EdgeS000G005082Y = q11EdgeS000G005082F04 := by
  rw [q11EdgeS000G005082F04U_exact]
  exact q11EdgeS000G005082F04AtU_exact

end Li2Lean.P0.Q11Data
end
