/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082F04U : Rat := ((1668536881810991972789 : Rat) / 266039101064644805000)
def q11EdgeS004G034082F04LogArgument : Rat := ((2853278455942168959624597842146194116438521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082F04AtanArgument : Rat := ((1668536881810991972789 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082F04U_exact : q11EdgeS004G034082X + frequencyEdge 4 = q11EdgeS004G034082F04U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 2 + (9 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (1668536881810991972789 : Int) * 266039101064644805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G034082X + frequencyEdge 4) = N3.frac (1668536881810991972789) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082F04U = N3.frac (1668536881810991972789) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1668536881810991972789 : Int) * 266039101064644805000 = (1668536881810991972789 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X + frequencyEdge 4) = q11EdgeS004G034082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082F04LogArgument_exact : q11EdgeS004G034082F04U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082F04LogArgument := by
  have hBridge1 : q11EdgeS004G034082F04U = N3.frac (1668536881810991972789) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1668536881810991972789 : Int) * (1668536881810991972789 : Int) * (70776803295284292617219560813488025000000 : Int) = (2784015325963548195244497842146194116438521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082F04U * q11EdgeS004G034082F04U) = N3.frac (2784015325963548195244497842146194116438521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04U ^ 2) = (q11EdgeS004G034082F04U * q11EdgeS004G034082F04U) := pow_two q11EdgeS004G034082F04U
  have hBridge8 : (q11EdgeS004G034082F04U ^ 2) = N3.frac (2784015325963548195244497842146194116438521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2784015325963548195244497842146194116438521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (2853278455942168959624597842146194116438521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082F04U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (2853278455942168959624597842146194116438521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082F04LogArgument = N3.frac (2853278455942168959624597842146194116438521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2853278455942168959624597842146194116438521 : Int) * 70776803295284292617219560813488025000000 = (2853278455942168959624597842146194116438521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082F04U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082F04AtanArgument_exact : q11EdgeS004G034082F04U / q11EdgeS004G034082Y = q11EdgeS004G034082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G034082F04U = N3.frac (1668536881810991972789) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1668536881810991972789 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (1668536881810991972789 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082F04U / q11EdgeS004G034082Y) = N3.frac (1668536881810991972789) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082F04AtanArgument = N3.frac (1668536881810991972789) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1668536881810991972789 : Int) * 263178893490000000000 = (1668536881810991972789 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082F04U / q11EdgeS004G034082Y) = q11EdgeS004G034082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082F04LogK : Int := 5
def q11EdgeS004G034082F04LogDown : Rat := ((1385169952197 : Rat) / 1099511627776)
def q11EdgeS004G034082F04LogUp : Rat := ((692584976099 : Rat) / 549755813888)
def q11EdgeS004G034082F04LogY : Rat := ((285658324421 : Rat) / 2484681579973)
theorem q11EdgeS004G034082F04LogK_exact : logRed q11EdgeS004G034082F04LogArgument = q11EdgeS004G034082F04LogK := by
  have hBridge1 : q11EdgeS004G034082F04LogArgument = N3.frac (2853278455942168959624597842146194116438521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2399937914437313335508990640805674896119 : Int) * 2853278455942168959624597842146194116438521 + (96750500560103901246413103495868765381637 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082F04LogArgument.num = (2853278455942168959624597842146194116438521 : Int) ∧ q11EdgeS004G034082F04LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-2399937914437313335508990640805674896119) (96750500560103901246413103495868765381637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 2853278455942168959624597842146194116438521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2853278455942168959624597842146194116438521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2853278455942168959624597842146194116438521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4529715410898194727502051892063233600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2853278455942168959624597842146194116438521 : Int) * 1 * (4529715410898194727502051892063233600000000 : Int) = (2853278455942168959624597842146194116438521 : Int) * 70776803295284292617219560813488025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082F04LogArgument / pow2z (6 : Int)) = N3.frac (2853278455942168959624597842146194116438521) (4529715410898194727502051892063233600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4529715410898194727502051892063233600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4529715410898194727502051892063233599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2853278455942168959624597842146194116438521 : Int) * 3 ≤ (4 : Int) * 4529715410898194727502051892063233600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9559026275766272031134414041814352050684437 rfl
  have hBridge42 : (q11EdgeS004G034082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (4529715410898194727502051892063233600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4529715410898194727502051892063233599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (2853278455942168959624597842146194116438521 : Int) * 3 < (2 : Int) * 4529715410898194727502051892063233600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499595453969882576130310257687884850684436 rfl
  have hBridge46 : (q11EdgeS004G034082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 135 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G034082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2853278455942168959624597842146194116438521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G034082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G034082F04LogDown_exact : rdn (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK) = q11EdgeS004G034082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogArgument = N3.frac (2853278455942168959624597842146194116438521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2264857705449097363751025946031616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2853278455942168959624597842146194116438521 : Int) * 1 * (2264857705449097363751025946031616800000000 : Int) = (2853278455942168959624597842146194116438521 : Int) * 70776803295284292617219560813488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK) = N3.frac (2853278455942168959624597842146194116438521) (2264857705449097363751025946031616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2264857705449097363751025946031616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1385169952197 : Int) * 2264857705449097363751025946031616800000000 ≤ (2853278455942168959624597842146194116438521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232790753054665033217645621970194939959296 rfl
  have hInt18 : (2853278455942168959624597842146194116438521 : Int) * 1099511627776 < ((1385169952197 : Int)+1) * 2264857705449097363751025946031616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032066952394432330533380324061421860040703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK)) = N3.frac (1385169952197) 1099511627776 := root129_rdn_cert (1385169952197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F04LogDown = N3.frac (1385169952197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1385169952197 : Int) * 1099511627776 = (1385169952197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK)) = q11EdgeS004G034082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F04LogUp_exact : rup (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK) = q11EdgeS004G034082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogArgument = N3.frac (2853278455942168959624597842146194116438521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2264857705449097363751025946031616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2853278455942168959624597842146194116438521 : Int) * 1 * (2264857705449097363751025946031616800000000 : Int) = (2853278455942168959624597842146194116438521 : Int) * 70776803295284292617219560813488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK) = N3.frac (2853278455942168959624597842146194116438521) (2264857705449097363751025946031616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2264857705449097363751025946031616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1385169952198 : Int)-1) * 2264857705449097363751025946031616800000000 < (2853278455942168959624597842146194116438521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1232790753054665033217645621970194939959295 rfl
  have hInt18 : (2853278455942168959624597842146194116438521 : Int) * 1099511627776 ≤ (1385169952198 : Int) * 2264857705449097363751025946031616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032066952394432330533380324061421860040704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK)) = N3.frac (1385169952198) 1099511627776 := root129_rup_cert (1385169952198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F04LogUp = N3.frac (692584976099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1385169952198 : Int) * 549755813888 = (692584976099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082F04LogArgument / pow2z q11EdgeS004G034082F04LogK)) = q11EdgeS004G034082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F04LogY_exact : logCoordinate q11EdgeS004G034082F04LogDown = q11EdgeS004G034082F04LogY := by
  have hBridge1 : q11EdgeS004G034082F04LogDown = N3.frac (1385169952197) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1385169952197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (285658324421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082F04LogDown - (1 : Rat)) = N3.frac (285658324421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1385169952197 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2484681579973 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082F04LogDown + (1 : Rat)) = N3.frac (2484681579973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285658324421 : Int) * 1099511627776 * (2484681579973 : Int) = (285658324421 : Int) * 1099511627776 * (2484681579973 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082F04LogDown - (1 : Rat)) / (q11EdgeS004G034082F04LogDown + (1 : Rat))) = N3.frac (285658324421) (2484681579973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082F04LogDown = ((q11EdgeS004G034082F04LogDown - (1 : Rat)) / (q11EdgeS004G034082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082F04LogDown = N3.frac (285658324421) (2484681579973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt23 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285658324421 : Int) * 2484681579973 = (285658324421 : Int) * 2484681579973 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082F04LogDown = q11EdgeS004G034082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082F04LogH0 : Rat := ((31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652 : Rat) / 31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785)
def q11EdgeS004G034082F04LogH1 : Rat := ((1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987 : Rat) / 5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665)
def q11EdgeS004G034082F04LogH2 : Rat := ((164619350109754235201426521317614109489933707793593092385128568244053042745952 : Rat) / 815319221749542310554447124598106934502955454337274014250843693689005094594385)
def q11EdgeS004G034082F04LogH3 : Rat := ((3812482425494331493249699728253126997667634139634815 : Rat) / 26412906631277286492605684356392117207078886672208613)
def q11EdgeS004G034082F04LogH4 : Rat := ((68644474197227479106355188 : Rat) / 611190612831855235873392171)
def q11EdgeS004G034082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F04LogP1 : Rat := ((81600678311013284985241 : Rat) / 6173642553857123594680729)
def q11EdgeS004G034082F04LogP2 : Rat := ((6658670700817473940335034624106734853587828081 : Rat) / 38113862382795507204337206863480688610503443971441)
def q11EdgeS004G034082F04LogP3 : Rat := ((543352045836376076074889807192712729565768525378192065782953330352521 : Rat) / 235301362698280609106622546781560442857995802117539398052191542190189060489)
def q11EdgeS004G034082F04LogP4 : Rat := ((44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561 : Rat) / 1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481)
def q11EdgeS004G034082F04LogP5 : Rat := ((3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201 : Rat) / 8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649)
def q11EdgeS004G034082F04LogP6 : Rat := ((295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441 : Rat) / 55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121)
theorem q11EdgeS004G034082F04LogH6_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 6 0 = q11EdgeS004G034082F04LogH6 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082F04LogH5_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 5 1 = q11EdgeS004G034082F04LogH5 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81600678311013284985241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6173642553857123594680729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH6)) = q11EdgeS004G034082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 5 0 q11EdgeS004G034082F04LogH6 q11EdgeS004G034082F04LogH5 q11EdgeS004G034082F04LogH6_exact hBridge32
theorem q11EdgeS004G034082F04LogH4_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 4 2 = q11EdgeS004G034082F04LogH4 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH4 = N3.frac (68644474197227479106355188) (611190612831855235873392171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67910068092428359541488019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81600678311013284985241 : Int) * (1 : Int) * (67910068092428359541488019 : Int) = (81600678311013284985241 : Int) * 6173642553857123594680729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH5) = N3.frac (81600678311013284985241) (67910068092428359541488019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67910068092428359541488019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (611190612831855235873392171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67910068092428359541488019 + (81600678311013284985241 : Int) * 9) * (611190612831855235873392171 : Int) = (68644474197227479106355188 : Int) * 9 * 67910068092428359541488019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH5)) = N3.frac (68644474197227479106355188) (611190612831855235873392171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611190612831855235873392171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611190612831855235873392171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68644474197227479106355188 : Int) * 611190612831855235873392171 = (68644474197227479106355188 : Int) * 611190612831855235873392171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH5)) = q11EdgeS004G034082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 4 1 q11EdgeS004G034082F04LogH5 q11EdgeS004G034082F04LogH4 q11EdgeS004G034082F04LogH5_exact hBridge32
theorem q11EdgeS004G034082F04LogH3_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 3 3 = q11EdgeS004G034082F04LogH3 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH3 = N3.frac (3812482425494331493249699728253126997667634139634815) (26412906631277286492605684356392117207078886672208613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F04LogH4 = N3.frac (68644474197227479106355188) (611190612831855235873392171) := rfl
  have hInt19 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (611190612831855235873392171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3773272375896755213229383479484588172439840953172659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81600678311013284985241 : Int) * (68644474197227479106355188 : Int) * (3773272375896755213229383479484588172439840953172659 : Int) = (5601435656796611431473749824076975032541883780308 : Int) * 6173642553857123594680729 * 611190612831855235873392171 := rfl
  have hBridge23 : ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH4) = N3.frac (5601435656796611431473749824076975032541883780308) (3773272375896755213229383479484588172439840953172659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3773272375896755213229383479484588172439840953172659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26412906631277286492605684356392117207078886672208613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3773272375896755213229383479484588172439840953172659 + (5601435656796611431473749824076975032541883780308 : Int) * 7) * (26412906631277286492605684356392117207078886672208613 : Int) = (3812482425494331493249699728253126997667634139634815 : Int) * 7 * 3773272375896755213229383479484588172439840953172659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH4)) = N3.frac (3812482425494331493249699728253126997667634139634815) (26412906631277286492605684356392117207078886672208613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26412906631277286492605684356392117207078886672208613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26412906631277286492605684356392117207078886672208613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3812482425494331493249699728253126997667634139634815 : Int) * 26412906631277286492605684356392117207078886672208613 = (3812482425494331493249699728253126997667634139634815 : Int) * 26412906631277286492605684356392117207078886672208613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH4)) = q11EdgeS004G034082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 3 2 q11EdgeS004G034082F04LogH4 q11EdgeS004G034082F04LogH3 q11EdgeS004G034082F04LogH4_exact hBridge32
theorem q11EdgeS004G034082F04LogH2_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 2 4 = q11EdgeS004G034082F04LogH2 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH2 = N3.frac (164619350109754235201426521317614109489933707793593092385128568244053042745952) (815319221749542310554447124598106934502955454337274014250843693689005094594385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F04LogH3 = N3.frac (3812482425494331493249699728253126997667634139634815) (26412906631277286492605684356392117207078886672208613) := rfl
  have hInt19 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26412906631277286492605684356392117207078886672208613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163063844349908462110889424919621386900591090867454802850168738737801018918877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81600678311013284985241 : Int) * (3812482425494331493249699728253126997667634139634815 : Int) * (163063844349908462110889424919621386900591090867454802850168738737801018918877 : Int) = (311101151969154618107419279598544517868523385227657906991965901250404765415 : Int) * 6173642553857123594680729 * 26412906631277286492605684356392117207078886672208613 := rfl
  have hBridge23 : ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH3) = N3.frac (311101151969154618107419279598544517868523385227657906991965901250404765415) (163063844349908462110889424919621386900591090867454802850168738737801018918877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163063844349908462110889424919621386900591090867454802850168738737801018918877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (815319221749542310554447124598106934502955454337274014250843693689005094594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163063844349908462110889424919621386900591090867454802850168738737801018918877 + (311101151969154618107419279598544517868523385227657906991965901250404765415 : Int) * 5) * (815319221749542310554447124598106934502955454337274014250843693689005094594385 : Int) = (164619350109754235201426521317614109489933707793593092385128568244053042745952 : Int) * 5 * 163063844349908462110889424919621386900591090867454802850168738737801018918877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH3)) = N3.frac (164619350109754235201426521317614109489933707793593092385128568244053042745952) (815319221749542310554447124598106934502955454337274014250843693689005094594385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (815319221749542310554447124598106934502955454337274014250843693689005094594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (815319221749542310554447124598106934502955454337274014250843693689005094594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164619350109754235201426521317614109489933707793593092385128568244053042745952 : Int) * 815319221749542310554447124598106934502955454337274014250843693689005094594385 = (164619350109754235201426521317614109489933707793593092385128568244053042745952 : Int) * 815319221749542310554447124598106934502955454337274014250843693689005094594385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH3)) = q11EdgeS004G034082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 2 3 q11EdgeS004G034082F04LogH3 q11EdgeS004G034082F04LogH2 q11EdgeS004G034082F04LogH3_exact hBridge32
theorem q11EdgeS004G034082F04LogH1_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 1 5 = q11EdgeS004G034082F04LogH1 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH1 = N3.frac (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987) (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F04LogH2 = N3.frac (164619350109754235201426521317614109489933707793593092385128568244053042745952) (815319221749542310554447124598106934502955454337274014250843693689005094594385) := rfl
  have hInt19 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (815319221749542310554447124598106934502955454337274014250843693689005094594385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81600678311013284985241 : Int) * (164619350109754235201426521317614109489933707793593092385128568244053042745952 : Int) * (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) = (13433050632074124855578028951087201000520663257698370645896686308565678462450170955405973114432494432 : Int) * 6173642553857123594680729 * 815319221749542310554447124598106934502955454337274014250843693689005094594385 := rfl
  have hBridge23 : ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH2) = N3.frac (13433050632074124855578028951087201000520663257698370645896686308565678462450170955405973114432494432) (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 + (13433050632074124855578028951087201000520663257698370645896686308565678462450170955405973114432494432 : Int) * 3) * (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) = (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987 : Int) * 3 * 5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH2)) = N3.frac (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987) (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987 : Int) * 5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 = (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987 : Int) * 5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH2)) = q11EdgeS004G034082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 1 4 q11EdgeS004G034082F04LogH2 q11EdgeS004G034082F04LogH1 q11EdgeS004G034082F04LogH2_exact hBridge32
theorem q11EdgeS004G034082F04LogH0_exact : hsum (q11EdgeS004G034082F04LogY ^ 2) 0 6 = q11EdgeS004G034082F04LogH0 := by
  have hBridge1 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt2 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge6 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge8 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F04LogH0 = N3.frac (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652) (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F04LogH1 = N3.frac (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987) (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665) := rfl
  have hInt19 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81600678311013284985241 : Int) * (1691262864755623077812623996746821212244435048303726299466185552389628334107651255151798303933709529987 : Int) * (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) = (138008196966286366803152582124996967956549462628384449033431756408755610845611342960117370436279903991066563175305258341921867 : Int) * 6173642553857123594680729 * 5033489442370646858871137903387202033731743155138083786460866598243187966935603252589176992457831106665 := rfl
  have hBridge23 : ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH1) = N3.frac (138008196966286366803152582124996967956549462628384449033431756408755610845611342960117370436279903991066563175305258341921867) (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 + (138008196966286366803152582124996967956549462628384449033431756408755610845611342960117370436279903991066563175305258341921867 : Int) * 1) * (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) = (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652 : Int) * 1 * 31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH1)) = N3.frac (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652) (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652 : Int) * 31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 = (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652 : Int) * 31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F04LogY ^ 2) * q11EdgeS004G034082F04LogH1)) = q11EdgeS004G034082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 0 5 q11EdgeS004G034082F04LogH1 q11EdgeS004G034082F04LogH0 q11EdgeS004G034082F04LogH1_exact hBridge32
theorem q11EdgeS004G034082F04LogP0_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F04LogP0 := by
  have hBridge1 : q11EdgeS004G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082F04LogP1_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F04LogP1 := by
  have hBridge1 : q11EdgeS004G034082F04LogP1 = N3.frac (81600678311013284985241) (6173642553857123594680729) := rfl
  have hBridge2 : q11EdgeS004G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt4 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge8 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge10 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81600678311013284985241 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 1 * 6173642553857123594680729 := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogP0 * (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81600678311013284985241 : Int) * 6173642553857123594680729 = (81600678311013284985241 : Int) * 6173642553857123594680729 := rfl
  have hBridge19 : (q11EdgeS004G034082F04LogP0 * (q11EdgeS004G034082F04LogY ^ 2)) = q11EdgeS004G034082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 0 q11EdgeS004G034082F04LogP0 q11EdgeS004G034082F04LogP1 q11EdgeS004G034082F04LogP0_exact hBridge19
theorem q11EdgeS004G034082F04LogP2_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F04LogP2 := by
  have hBridge1 : q11EdgeS004G034082F04LogP2 = N3.frac (6658670700817473940335034624106734853587828081) (38113862382795507204337206863480688610503443971441) := rfl
  have hBridge2 : q11EdgeS004G034082F04LogP1 = N3.frac (81600678311013284985241) (6173642553857123594680729) := rfl
  have hBridge3 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt4 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge8 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge10 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge9.trans hBridge8
  have hInt11 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38113862382795507204337206863480688610503443971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81600678311013284985241 : Int) * (81600678311013284985241 : Int) * (38113862382795507204337206863480688610503443971441 : Int) = (6658670700817473940335034624106734853587828081 : Int) * 6173642553857123594680729 * 6173642553857123594680729 := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogP1 * (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (6658670700817473940335034624106734853587828081) (38113862382795507204337206863480688610503443971441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38113862382795507204337206863480688610503443971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38113862382795507204337206863480688610503443971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6658670700817473940335034624106734853587828081 : Int) * 38113862382795507204337206863480688610503443971441 = (6658670700817473940335034624106734853587828081 : Int) * 38113862382795507204337206863480688610503443971441 := rfl
  have hBridge19 : (q11EdgeS004G034082F04LogP1 * (q11EdgeS004G034082F04LogY ^ 2)) = q11EdgeS004G034082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 1 q11EdgeS004G034082F04LogP1 q11EdgeS004G034082F04LogP2 q11EdgeS004G034082F04LogP1_exact hBridge19
theorem q11EdgeS004G034082F04LogP3_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F04LogP3 := by
  have hBridge1 : q11EdgeS004G034082F04LogP3 = N3.frac (543352045836376076074889807192712729565768525378192065782953330352521) (235301362698280609106622546781560442857995802117539398052191542190189060489) := rfl
  have hBridge2 : q11EdgeS004G034082F04LogP2 = N3.frac (6658670700817473940335034624106734853587828081) (38113862382795507204337206863480688610503443971441) := rfl
  have hBridge3 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt4 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge8 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge10 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge9.trans hBridge8
  have hInt11 : (38113862382795507204337206863480688610503443971441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235301362698280609106622546781560442857995802117539398052191542190189060489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6658670700817473940335034624106734853587828081 : Int) * (81600678311013284985241 : Int) * (235301362698280609106622546781560442857995802117539398052191542190189060489 : Int) = (543352045836376076074889807192712729565768525378192065782953330352521 : Int) * 38113862382795507204337206863480688610503443971441 * 6173642553857123594680729 := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogP2 * (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (543352045836376076074889807192712729565768525378192065782953330352521) (235301362698280609106622546781560442857995802117539398052191542190189060489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235301362698280609106622546781560442857995802117539398052191542190189060489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235301362698280609106622546781560442857995802117539398052191542190189060489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (543352045836376076074889807192712729565768525378192065782953330352521 : Int) * 235301362698280609106622546781560442857995802117539398052191542190189060489 = (543352045836376076074889807192712729565768525378192065782953330352521 : Int) * 235301362698280609106622546781560442857995802117539398052191542190189060489 := rfl
  have hBridge19 : (q11EdgeS004G034082F04LogP2 * (q11EdgeS004G034082F04LogY ^ 2)) = q11EdgeS004G034082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 2 q11EdgeS004G034082F04LogP2 q11EdgeS004G034082F04LogP3 q11EdgeS004G034082F04LogP2_exact hBridge19
theorem q11EdgeS004G034082F04LogP4_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F04LogP4 := by
  have hBridge1 : q11EdgeS004G034082F04LogP4 = N3.frac (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561) (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481) := rfl
  have hBridge2 : q11EdgeS004G034082F04LogP3 = N3.frac (543352045836376076074889807192712729565768525378192065782953330352521) (235301362698280609106622546781560442857995802117539398052191542190189060489) := rfl
  have hBridge3 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt4 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge8 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge10 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge9.trans hBridge8
  have hInt11 : (235301362698280609106622546781560442857995802117539398052191542190189060489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543352045836376076074889807192712729565768525378192065782953330352521 : Int) * (81600678311013284985241 : Int) * (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 : Int) = (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561 : Int) * 235301362698280609106622546781560442857995802117539398052191542190189060489 * 6173642553857123594680729 := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogP3 * (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561) (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561 : Int) * 1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 = (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561 : Int) * 1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 := rfl
  have hBridge19 : (q11EdgeS004G034082F04LogP3 * (q11EdgeS004G034082F04LogY ^ 2)) = q11EdgeS004G034082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 3 q11EdgeS004G034082F04LogP3 q11EdgeS004G034082F04LogP4 q11EdgeS004G034082F04LogP3_exact hBridge19
theorem q11EdgeS004G034082F04LogP5_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F04LogP5 := by
  have hBridge1 : q11EdgeS004G034082F04LogP5 = N3.frac (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201) (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649) := rfl
  have hBridge2 : q11EdgeS004G034082F04LogP4 = N3.frac (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561) (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481) := rfl
  have hBridge3 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt4 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge8 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge10 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge9.trans hBridge8
  have hInt11 : (1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44337895501925069549713150113176945833030272681129724433925796673159368184975156038812142561 : Int) * (81600678311013284985241 : Int) * (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 : Int) = (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201 : Int) * 1452666505734674418144628543546090053025034099606950587723193823446807494065109163806400286423616481 * 6173642553857123594680729 := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogP4 * (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201) (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201 : Int) * 8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 = (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201 : Int) * 8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 := rfl
  have hBridge19 : (q11EdgeS004G034082F04LogP4 * (q11EdgeS004G034082F04LogY ^ 2)) = q11EdgeS004G034082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 4 q11EdgeS004G034082F04LogP4 q11EdgeS004G034082F04LogP5 q11EdgeS004G034082F04LogP4_exact hBridge19
theorem q11EdgeS004G034082F04LogP6_exact : (q11EdgeS004G034082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F04LogP6 := by
  have hBridge1 : q11EdgeS004G034082F04LogP6 = N3.frac (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441) (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121) := rfl
  have hBridge2 : q11EdgeS004G034082F04LogP5 = N3.frac (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201) (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649) := rfl
  have hBridge3 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hInt4 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge8 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge10 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge9.trans hBridge8
  have hInt11 : (8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3618002347839910509839804459547861036857612372582491387215730523059182712586657740557316955586759985808094472942201 : Int) * (81600678311013284985241 : Int) * (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 : Int) = (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441 : Int) * 8968243756366519252725792050296797079153761946325564858069610686219035911101204001645782117127751120924522618249214737494649 * 6173642553857123594680729 := rfl
  have hBridge15 : (q11EdgeS004G034082F04LogP5 * (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441) (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441 : Int) * 55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 = (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441 : Int) * 55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 := rfl
  have hBridge19 : (q11EdgeS004G034082F04LogP5 * (q11EdgeS004G034082F04LogY ^ 2)) = q11EdgeS004G034082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04LogY ^ 2) 5 q11EdgeS004G034082F04LogP5 q11EdgeS004G034082F04LogP6 q11EdgeS004G034082F04LogP5_exact hBridge19
def q11EdgeS004G034082F04LogPositive : QI := ⟨((4064556539363 : Rat) / 1099511627776), ((508069567421 : Rat) / 137438953472)⟩
theorem q11EdgeS004G034082F04LogPositive_exact : logPos q11EdgeS004G034082F04LogArgument q11EdgeS004G034082F04LogK = q11EdgeS004G034082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082F04LogArgument q11EdgeS004G034082F04LogK q11EdgeS004G034082F04LogDown q11EdgeS004G034082F04LogUp q11EdgeS004G034082F04LogY q11EdgeS004G034082F04LogH0 q11EdgeS004G034082F04LogP6 q11EdgeS004G034082F04LogPositive
    q11EdgeS004G034082F04LogDown_exact q11EdgeS004G034082F04LogUp_exact q11EdgeS004G034082F04LogY_exact q11EdgeS004G034082F04LogH0_exact q11EdgeS004G034082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F04LogDown = N3.frac (1385169952197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082F04LogUp = N3.frac (692584976099) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082F04LogY = N3.frac (285658324421) (2484681579973) := rfl
  have hBridge7 : q11EdgeS004G034082F04LogH0 = N3.frac (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652) (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785) := rfl
  have hBridge8 : q11EdgeS004G034082F04LogP6 = N3.frac (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441) (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1385169952197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1385169952196 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2484681579973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2484681579972 rfl
  have hInt15 : (0 : Int) * 2484681579973 ≤ (285658324421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285658324421 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (285658324421 : Int) * (31212972812776275577498022036403398847224334606646466682244632784157715042811283208662752406283937537994537435408834323760880652 : Int) * (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) = (8916245513895898222609029106360729179927466390431273802370004832342937032929457442699494364453055428269743588449846128026325794117678002492 : Int) * 2484681579973 * 31074964615809989210694869454278401879267785144018082233211201027748959431965671865702635035847657634003470872233529065418958785 := rfl
  have hBridge21 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0) = N3.frac (8916245513895898222609029106360729179927466390431273802370004832342937032929457442699494364453055428269743588449846128026325794117678002492) (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8916245513895898222609029106360729179927466390431273802370004832342937032929457442699494364453055428269743588449846128026325794117678002492 : Int) * (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) = (17832491027791796445218058212721458359854932780862547604740009664685874065858914885398988728906110856539487176899692256052651588235356004984 : Int) * 1 * 77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) = N3.frac (17832491027791796445218058212721458359854932780862547604740009664685874065858914885398988728906110856539487176899692256052651588235356004984) (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (137568697373782965179094778383940847754251978124278146805697389425231617174183437390850248269100245945795149815463508373887883140461700542786998787799428966363733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (285658324421 : Int) * (295231445714575328348258840406062203564268360842045128336507221762150306740438103450381954843117898215562771625360107401833881814131055441 : Int) * (137568697373782965179094778383940847754251978124278146805697389425231617174183437390850248269100245945795149815463508373887883140461700542786998787799428966363733 : Int) = (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * 2484681579973 * 55366731287667801249551586009535572190505569157647072496490218429774350833231252458251609079612140639342880149948938784315575957076246805688500919121 := rfl
  have hBridge31 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) = N3.frac (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661) (137568697373782965179094778383940847754251978124278146805697389425231617174183437390850248269100245945795149815463508373887883140461700542786998787799428966363733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2484681579973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (285658324421 : Int) * (285658324421 : Int) * (6173642553857123594680729 : Int) = (81600678311013284985241 : Int) * 2484681579973 * 2484681579973 := rfl
  have hBridge36 : (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) = N3.frac (81600678311013284985241) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082F04LogY ^ 2) = (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogY) := pow_two q11EdgeS004G034082F04LogY
  have hBridge38 : (q11EdgeS004G034082F04LogY ^ 2) = N3.frac (81600678311013284985241) (6173642553857123594680729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6173642553857123594680729 - (81600678311013284985241 : Int) * 1) * (6173642553857123594680729 : Int) = (6092041875546110309695488 : Int) * 1 * 6173642553857123594680729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2)) = N3.frac (6092041875546110309695488) (6173642553857123594680729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (137568697373782965179094778383940847754251978124278146805697389425231617174183437390850248269100245945795149815463508373887883140461700542786998787799428966363733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6173642553857123594680729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (135750370685424616493630213827086679397579961452798221472523092048743540538865572343483985868779439454620913655316052674713150846041730730579333914423198299979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6092041875546110309695488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * 6173642553857123594680729 * (135750370685424616493630213827086679397579961452798221472523092048743540538865572343483985868779439454620913655316052674713150846041730730579333914423198299979776 : Int) = (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * 137568697373782965179094778383940847754251978124278146805697389425231617174183437390850248269100245945795149815463508373887883140461700542786998787799428966363733 * (6092041875546110309695488 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))) = N3.frac (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661) (135750370685424616493630213827086679397579961452798221472523092048743540538865572343483985868779439454620913655316052674713150846041730730579333914423198299979776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (135750370685424616493630213827086679397579961452798221472523092048743540538865572343483985868779439454620913655316052674713150846041730730579333914423198299979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * (67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 : Int) = (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * 1 * 135750370685424616493630213827086679397579961452798221472523092048743540538865572343483985868779439454620913655316052674713150846041730730579333914423198299979776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2)))) = N3.frac (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661) (67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G034082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G034082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G034082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((692584976099 : Int) * 1099511627776 - (1385169952197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G034082F04LogUp - q11EdgeS004G034082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1385169952197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1385169952197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1385169952197 : Int) = (1 : Int) * 1099511627776 * (1385169952197 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082F04LogUp - q11EdgeS004G034082F04LogDown) / q11EdgeS004G034082F04LogDown) = N3.frac (1) (1385169952197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17832491027791796445218058212721458359854932780862547604740009664685874065858914885398988728906110856539487176899692256052651588235356004984 : Int) * 67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 - (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * 77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805) * (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) = (18106047014337246025881063864640646686922840020463576025254772478561262790079147349154889929254173227750367955446431305067562179052441472081928549246305198790568577 : Int) * 77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 * 67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) = N3.frac (18106047014337246025881063864640646686922840020463576025254772478561262790079147349154889929254173227750367955446431305067562179052441472081928549246305198790568577) (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((18106047014337246025881063864640646686922840020463576025254772478561262790079147349154889929254173227750367955446431305067562179052441472081928549246305198790568577 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640) * (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 : Int) = (5527597830052027600786024050085553304245773131027769683093395436120153270483624320539118560880157511789278250237291776525691529817342556234601760666589674582328523378328213025213 : Int) * 78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogK : Rat) * L2.lo)) = N3.frac (5527597830052027600786024050085553304245773131027769683093395436120153270483624320539118560880157511789278250237291776525691529817342556234601760666589674582328523378328213025213) (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17832491027791796445218058212721458359854932780862547604740009664685874065858914885398988728906110856539487176899692256052651588235356004984 : Int) * 67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 + (84335320099215009313549521903196180320867913944922820007472560012141723621424730795099167932939544727612887208047051031144466421610821057376315224661 : Int) * 77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805) * (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) = (18106047014532060615310250536154946082519223197004780906467544192778524403707194730720381057390852305675458303767217074518150866934385189515849545888844486959535487 : Int) * 77211392179215832927185411424861435865988532783999145912896647223028205937023146172372497890659343463386918976187089413690796591102368412805 * 67875185342712308246815106913543339698789980726399110736261546024371770269432786171741992934389719727310456827658026337356575423020865365289666957211599149989888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) = N3.frac (18106047014532060615310250536154946082519223197004780906467544192778524403707194730720381057390852305675458303767217074518150866934385189515849545888844486959535487) (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1385169952197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18106047014532060615310250536154946082519223197004780906467544192778524403707194730720381057390852305675458303767217074518150866934385189515849545888844486959535487 : Int) * 1385169952197 + (1 : Int) * 78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640) * (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) = (18106047014588657164308797680406280276251162973580955359718667420731646223773491112601565901918701685032507624565438419012559460309827072995738263870052534340916607 : Int) * 78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 * 1385169952197 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogUp - q11EdgeS004G034082F04LogDown) / q11EdgeS004G034082F04LogDown)) = N3.frac (18106047014588657164308797680406280276251162973580955359718667420731646223773491112601565901918701685032507624565438419012559460309827072995738263870052534340916607) (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18106047014588657164308797680406280276251162973580955359718667420731646223773491112601565901918701685032507624565438419012559460309827072995738263870052534340916607 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640) * (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 : Int) = (5527597830056822887705040182652382931653870974112926927226856569712097741808473529213309519780046557455476020896072975892646622618190767580504087969363967204606657851707290652227 : Int) * 78395839070832716025071448485142557352102427738990972900382085658149394661194868028362001839220126285043577635945020419646844613589099496909565335579397018238320640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogUp - q11EdgeS004G034082F04LogDown) / q11EdgeS004G034082F04LogDown)) + ((q11EdgeS004G034082F04LogK : Rat) * L2.hi)) = N3.frac (5527597830056822887705040182652382931653870974112926927226856569712097741808473529213309519780046557455476020896072975892646622618190767580504087969363967204606657851707290652227) (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4064556539363 : Int) * 1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 ≤ (5527597830052027600786024050085553304245773131027769683093395436120153270483624320539118560880157511789278250237291776525691529817342556234601760666589674582328523378328213025213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1026433857001215189520005612709980176546254610466139245538352240586023957963138487752531267410994852989568517361636225804302325539834480998841071762724439933724184937230959116288 rfl
  have hInt114 : (5527597830052027600786024050085553304245773131027769683093395436120153270483624320539118560880157511789278250237291776525691529817342556234601760666589674582328523378328213025213 : Int) * 1099511627776 < ((4064556539363 : Int)+1) * 1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468848107698200323043155254697676633300669746738125832059877847803361163595906694062845049407626330120546107347398129734005715338253506841993838354985616719075815062769040883711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogK : Rat) * L2.lo))) = N3.frac (4064556539363) 1099511627776 := root129_rdn_cert (4064556539363 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4064556539368 : Int)-1) * 1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 < (5527597830056822887705040182652382931653870974112926927226856569712097741808473529213309519780046557455476020896072975892646622618190767580504087969363967204606657851707290652227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317779724183940946226410878220596231594424463749156519654491314417192178832157820370344826368819278327958402711873633804826012458622209815591513139863369560174365716857489457151 rfl
  have hInt118 : (5527597830056822887705040182652382931653870974112926927226856569712097741808473529213309519780046557455476020896072975892646622618190767580504087969363967204606657851707290652227 : Int) * 1099511627776 ≤ (4064556539368 : Int) * 1495281964699415512563160867407656809846924357204265077598230088389385121559045181815376316818621183110114624709034355538308040878087987840834910117710056652800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177502240515474566336749989187060578252499893455108557943738773972192942726887361445031490449801904782156221997160721733482028419465778025243396977846687092625634283142510542848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogUp - q11EdgeS004G034082F04LogDown) / q11EdgeS004G034082F04LogDown)) + ((q11EdgeS004G034082F04LogK : Rat) * L2.hi))) = N3.frac (4064556539368) 1099511627776 := root129_rup_cert (4064556539368 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082F04LogPositive.lo = N3.frac (4064556539363) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G034082F04LogPositive.hi = N3.frac (508069567421) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4064556539363 : Int) * 1099511627776 = (4064556539363 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogK : Rat) * L2.lo))) = q11EdgeS004G034082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4064556539368 : Int) * 137438953472 = (508069567421 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F04LogY * q11EdgeS004G034082F04LogP6) / ((1 : Rat) - (q11EdgeS004G034082F04LogY ^ 2))))) + ((q11EdgeS004G034082F04LogUp - q11EdgeS004G034082F04LogDown) / q11EdgeS004G034082F04LogDown)) + ((q11EdgeS004G034082F04LogK : Rat) * L2.hi))) = q11EdgeS004G034082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082F04LogValue : QI := ⟨((4064556539363 : Rat) / 1099511627776), ((508069567421 : Rat) / 137438953472)⟩
theorem q11EdgeS004G034082F04LogValue_exact : logI q11EdgeS004G034082F04LogArgument = q11EdgeS004G034082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082F04LogArgument q11EdgeS004G034082F04LogK q11EdgeS004G034082F04LogPositive q11EdgeS004G034082F04LogValue q11EdgeS004G034082F04LogK_exact q11EdgeS004G034082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F04LogArgument = N3.frac (2853278455942168959624597842146194116438521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (2853278455942168959624597842146194116438521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2853278455942168959624597842146194116438520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F04LogPositive.lo = N3.frac (4064556539363) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082F04LogPositive.hi = N3.frac (508069567421) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G034082F04LogValue.lo = N3.frac (4064556539363) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082F04LogValue.hi = N3.frac (508069567421) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4064556539363 : Int) * 1099511627776 = (4064556539363 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082F04LogPositive.lo = q11EdgeS004G034082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (508069567421 : Int) * 137438953472 = (508069567421 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G034082F04LogPositive.hi = q11EdgeS004G034082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082F04AtanMagnitude : Rat := ((1668536881810991972789 : Rat) / 263178893490000000000)
def q11EdgeS004G034082F04AtanReduced : Rat := ((263178893490000000000 : Rat) / 1668536881810991972789)
def q11EdgeS004G034082F04AtanRatio : Rat := ((-615821307850991972789 : Rat) / 6937326420733967891156)
def q11EdgeS004G034082F04AtanDown : Rat := ((-48801414807 : Rat) / 549755813888)
def q11EdgeS004G034082F04AtanUp : Rat := ((-97602829613 : Rat) / 1099511627776)
def q11EdgeS004G034082F04AtanIndex : Nat := 1
theorem q11EdgeS004G034082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082F04AtanArgument = q11EdgeS004G034082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082F04AtanArgument = N3.frac (1668536881810991972789) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (0 : Int) * 263178893490000000000 ≤ (1668536881810991972789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1668536881810991972789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082F04AtanMagnitude = N3.frac (1668536881810991972789) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1668536881810991972789 : Int) * 263178893490000000000 = (1668536881810991972789 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082F04AtanArgument = q11EdgeS004G034082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082F04AtanMagnitude = q11EdgeS004G034082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G034082F04AtanMagnitude = N3.frac (1668536881810991972789) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (1 : Int) * 263178893490000000000 < (1668536881810991972789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405357988320991972788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263178893490000000000 * (1668536881810991972789 : Int) = (263178893490000000000 : Int) * 1 * (1668536881810991972789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082F04AtanMagnitude) = N3.frac (263178893490000000000) (1668536881810991972789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082F04AtanReduced = N3.frac (263178893490000000000) (1668536881810991972789) := rfl
  have hInt14 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263178893490000000000 : Int) * 1668536881810991972789 = (263178893490000000000 : Int) * 1668536881810991972789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082F04AtanMagnitude) = q11EdgeS004G034082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082F04AtanIndex_exact : atIdx q11EdgeS004G034082F04AtanReduced = q11EdgeS004G034082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G034082F04AtanReduced = N3.frac (263178893490000000000) (1668536881810991972789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1668536881810991972789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1668536881810991972788 rfl
  have hInt12 : (1 : Int) * 1668536881810991972789 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436894266109008027211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1668536881810991972789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1668536881810991972788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263178893490000000000 : Int) * 8 < (3 : Int) * 1668536881810991972789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2900179497512975918366 rfl
  have hBridge25 : q11EdgeS004G034082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G034082F04AtanIndex]
theorem q11EdgeS004G034082F04AtanRatio_exact : (q11EdgeS004G034082F04AtanReduced - (q11EdgeS004G034082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082F04AtanReduced * ((q11EdgeS004G034082F04AtanIndex : Rat) / 4)) = q11EdgeS004G034082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G034082F04AtanReduced = N3.frac (263178893490000000000) (1668536881810991972789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G034082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G034082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6674147527243967891156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263178893490000000000 : Int) * 4 - (1 : Int) * 1668536881810991972789) * (6674147527243967891156 : Int) = (-615821307850991972789 : Int) * 1668536881810991972789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082F04AtanReduced - ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-615821307850991972789) (6674147527243967891156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263178893490000000000 : Int) * (1 : Int) * (1668536881810991972789 : Int) = (65794723372500000000 : Int) * 1668536881810991972789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082F04AtanReduced * ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (65794723372500000000) (1668536881810991972789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1668536881810991972789 + (65794723372500000000 : Int) * 1) * (1668536881810991972789 : Int) = (1734331605183491972789 : Int) * 1 * 1668536881810991972789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082F04AtanReduced * ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1734331605183491972789) (1668536881810991972789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6674147527243967891156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1668536881810991972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6937326420733967891156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1734331605183491972789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-615821307850991972789 : Int) * 1668536881810991972789 * (6937326420733967891156 : Int) = (-615821307850991972789 : Int) * 6674147527243967891156 * (1734331605183491972789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082F04AtanReduced - ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F04AtanReduced * ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-615821307850991972789) (6937326420733967891156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082F04AtanRatio = N3.frac (-615821307850991972789) (6937326420733967891156) := rfl
  have hInt35 : (6937326420733967891156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6937326420733967891156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-615821307850991972789 : Int) * 6937326420733967891156 = (-615821307850991972789 : Int) * 6937326420733967891156 := rfl
  have hBridge38 : ((q11EdgeS004G034082F04AtanReduced - ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F04AtanReduced * ((q11EdgeS004G034082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082F04AtanDown_exact : rdn q11EdgeS004G034082F04AtanRatio = q11EdgeS004G034082F04AtanDown := by
  have hBridge1 : q11EdgeS004G034082F04AtanRatio = N3.frac (-615821307850991972789) (6937326420733967891156) := rfl
  have hInt2 : 0 < (6937326420733967891156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-97602829614 : Int) * 6937326420733967891156 ≤ (-615821307850991972789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5208552445103076906520 rfl
  have hInt4 : (-615821307850991972789 : Int) * 1099511627776 < ((-97602829614 : Int)+1) * 6937326420733967891156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1728773975630890984635 rfl
  have hBridge5 : (rdn q11EdgeS004G034082F04AtanRatio) = N3.frac (-97602829614) 1099511627776 := root129_rdn_cert (-97602829614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97602829614 : Int) * 549755813888 = (-48801414807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082F04AtanRatio) = q11EdgeS004G034082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082F04AtanUp_exact : rup q11EdgeS004G034082F04AtanRatio = q11EdgeS004G034082F04AtanUp := by
  have hBridge1 : q11EdgeS004G034082F04AtanRatio = N3.frac (-615821307850991972789) (6937326420733967891156) := rfl
  have hInt2 : 0 < (6937326420733967891156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-97602829613 : Int)-1) * 6937326420733967891156 < (-615821307850991972789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5208552445103076906519 rfl
  have hInt4 : (-615821307850991972789 : Int) * 1099511627776 ≤ (-97602829613 : Int) * 6937326420733967891156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1728773975630890984636 rfl
  have hBridge5 : (rup q11EdgeS004G034082F04AtanRatio) = N3.frac (-97602829613) 1099511627776 := root129_rup_cert (-97602829613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F04AtanUp = N3.frac (-97602829613) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97602829613 : Int) * 1099511627776 = (-97602829613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082F04AtanRatio) = q11EdgeS004G034082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082F04AtanH0 : Rat := ((968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G034082F04AtanH1 : Rat := ((3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G034082F04AtanH2 : Rat := ((2113845894573984983119878217630954924915798263871768417434536481876278093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G034082F04AtanH3 : Rat := ((998663894465482680726668868890711881610550197735 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G034082F04AtanH4 : Rat := ((3303111801155746320816743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G034082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F04AtanP1 : Rat := ((2381578087164878847249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G034082F04AtanP2 : Rat := ((5671914185263923268263262299596159074868001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G034082F04AtanP3 : Rat := ((13508106535904196639906774731149876676285359185586353291716979249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G034082F04AtanP4 : Rat := ((32170610524998114483097570994441110773491117553951066803688867772136068821535573736001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G034082F04AtanP5 : Rat := ((76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G034082F04AtanP6 : Rat := ((182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G034082F04AtanH6_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 6 0 = q11EdgeS004G034082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082F04AtanH5_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 5 1 = q11EdgeS004G034082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2381578087164878847249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH6)) = q11EdgeS004G034082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F04AtanDown ^ 2) 5 0 q11EdgeS004G034082F04AtanH6 q11EdgeS004G034082F04AtanH5 q11EdgeS004G034082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9e8bfbd96111fc8 : q11EdgeS004G034082F04AtanH4 = N3.frac (3303111801155746320816743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanH4_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 4 2 = q11EdgeS004G034082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH4 = N3.frac (3303111801155746320816743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d9e8bfbd96111fc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2381578087164878847249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2381578087164878847249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH5) = N3.frac (-2381578087164878847249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2381578087164878847249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303111801155746320816743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH5)) = N3.frac (3303111801155746320816743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303111801155746320816743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303111801155746320816743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH5)) = q11EdgeS004G034082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F04AtanDown ^ 2) 4 1 q11EdgeS004G034082F04AtanH5 q11EdgeS004G034082F04AtanH4 q11EdgeS004G034082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_baa874eb13c8b2c0 : q11EdgeS004G034082F04AtanH3 = N3.frac (998663894465482680726668868890711881610550197735) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanH3_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 3 3 = q11EdgeS004G034082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH3 = N3.frac (998663894465482680726668868890711881610550197735) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_baa874eb13c8b2c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F04AtanH4 = N3.frac (3303111801155746320816743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d9e8bfbd96111fc8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2381578087164878847249 : Int) * (3303111801155746320816743 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-874068742787582219766350514533242057557632223 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH4) = N3.frac (-874068742787582219766350514533242057557632223) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-874068742787582219766350514533242057557632223 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998663894465482680726668868890711881610550197735 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH4)) = N3.frac (998663894465482680726668868890711881610550197735) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998663894465482680726668868890711881610550197735 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998663894465482680726668868890711881610550197735 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH4)) = q11EdgeS004G034082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F04AtanDown ^ 2) 3 2 q11EdgeS004G034082F04AtanH4 q11EdgeS004G034082F04AtanH3 q11EdgeS004G034082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_321016742604ebc8 : q11EdgeS004G034082F04AtanH2 = N3.frac (2113845894573984983119878217630954924915798263871768417434536481876278093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanH2_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 2 4 = q11EdgeS004G034082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH2 = N3.frac (2113845894573984983119878217630954924915798263871768417434536481876278093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_321016742604ebc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F04AtanH3 = N3.frac (998663894465482680726668868890711881610550197735) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_baa874eb13c8b2c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2381578087164878847249 : Int) * (998663894465482680726668868890711881610550197735 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2378396047501732682005317590073782887828659911342128311104195810781015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH3) = N3.frac (-2378396047501732682005317590073782887828659911342128311104195810781015) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2378396047501732682005317590073782887828659911342128311104195810781015 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113845894573984983119878217630954924915798263871768417434536481876278093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH3)) = N3.frac (2113845894573984983119878217630954924915798263871768417434536481876278093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113845894573984983119878217630954924915798263871768417434536481876278093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113845894573984983119878217630954924915798263871768417434536481876278093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH3)) = q11EdgeS004G034082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F04AtanDown ^ 2) 2 3 q11EdgeS004G034082F04AtanH3 q11EdgeS004G034082F04AtanH2 q11EdgeS004G034082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51e78a50f25ceeaa : q11EdgeS004G034082F04AtanH1 = N3.frac (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanH1_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 1 5 = q11EdgeS004G034082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH1 = N3.frac (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_51e78a50f25ceeaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F04AtanH2 = N3.frac (2113845894573984983119878217630954924915798263871768417434536481876278093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_321016742604ebc8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2381578087164878847249 : Int) * (2113845894573984983119878217630954924915798263871768417434536481876278093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5034289062160843310424756685179541546164452061068843607036573542460307960459344803612392016157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH2) = N3.frac (-5034289062160843310424756685179541546164452061068843607036573542460307960459344803612392016157) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5034289062160843310424756685179541546164452061068843607036573542460307960459344803612392016157 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH2)) = N3.frac (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH2)) = q11EdgeS004G034082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F04AtanDown ^ 2) 1 4 q11EdgeS004G034082F04AtanH2 q11EdgeS004G034082F04AtanH1 q11EdgeS004G034082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8aa04cccf047c5e9 : q11EdgeS004G034082F04AtanH0 = N3.frac (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanH0_exact : hsum (-q11EdgeS004G034082F04AtanDown ^ 2) 0 6 = q11EdgeS004G034082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge8 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (-2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F04AtanH0 = N3.frac (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8aa04cccf047c5e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F04AtanH1 = N3.frac (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_51e78a50f25ceeaa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2381578087164878847249 : Int) * (3197221386053948648670613842738514360213230241892228298982058322386504210593413417772133150008489 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2538144130947001892676540222274120659303534069541010161526256845726592622936960095725138469286953276636560620294765587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH1) = N3.frac (-2538144130947001892676540222274120659303534069541010161526256845726592622936960095725138469286953276636560620294765587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2538144130947001892676540222274120659303534069541010161526256845726592622936960095725138469286953276636560620294765587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH1)) = N3.frac (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F04AtanDown ^ 2)) * q11EdgeS004G034082F04AtanH1)) = q11EdgeS004G034082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F04AtanDown ^ 2) 0 5 q11EdgeS004G034082F04AtanH1 q11EdgeS004G034082F04AtanH0 q11EdgeS004G034082F04AtanH1_exact hBridge33
theorem q11EdgeS004G034082F04AtanP0_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9382e7753878040 : q11EdgeS004G034082F04AtanP1 = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanP1_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP1 = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9382e7753878040
  have hBridge2 : q11EdgeS004G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge10 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2381578087164878847249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04AtanP0 * (q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2381578087164878847249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2381578087164878847249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F04AtanP0 * (q11EdgeS004G034082F04AtanDown ^ 2)) = q11EdgeS004G034082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04AtanDown ^ 2) 0 q11EdgeS004G034082F04AtanP0 q11EdgeS004G034082F04AtanP1 q11EdgeS004G034082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_744bbbd3c6362c0c : q11EdgeS004G034082F04AtanP2 = N3.frac (5671914185263923268263262299596159074868001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanP2_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP2 = N3.frac (5671914185263923268263262299596159074868001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_744bbbd3c6362c0c
  have hBridge2 : q11EdgeS004G034082F04AtanP1 = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9382e7753878040
  have hBridge3 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge10 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2381578087164878847249 : Int) * (2381578087164878847249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5671914185263923268263262299596159074868001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04AtanP1 * (q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (5671914185263923268263262299596159074868001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5671914185263923268263262299596159074868001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5671914185263923268263262299596159074868001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F04AtanP1 * (q11EdgeS004G034082F04AtanDown ^ 2)) = q11EdgeS004G034082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04AtanDown ^ 2) 1 q11EdgeS004G034082F04AtanP1 q11EdgeS004G034082F04AtanP2 q11EdgeS004G034082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_162d7312c209b9df : q11EdgeS004G034082F04AtanP3 = N3.frac (13508106535904196639906774731149876676285359185586353291716979249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanP3_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP3 = N3.frac (13508106535904196639906774731149876676285359185586353291716979249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_162d7312c209b9df
  have hBridge2 : q11EdgeS004G034082F04AtanP2 = N3.frac (5671914185263923268263262299596159074868001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_744bbbd3c6362c0c
  have hBridge3 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge10 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5671914185263923268263262299596159074868001 : Int) * (2381578087164878847249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13508106535904196639906774731149876676285359185586353291716979249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04AtanP2 * (q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (13508106535904196639906774731149876676285359185586353291716979249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13508106535904196639906774731149876676285359185586353291716979249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13508106535904196639906774731149876676285359185586353291716979249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F04AtanP2 * (q11EdgeS004G034082F04AtanDown ^ 2)) = q11EdgeS004G034082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04AtanDown ^ 2) 2 q11EdgeS004G034082F04AtanP2 q11EdgeS004G034082F04AtanP3 q11EdgeS004G034082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc8358d57badd41c : q11EdgeS004G034082F04AtanP4 = N3.frac (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanP4_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP4 = N3.frac (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bc8358d57badd41c
  have hBridge2 : q11EdgeS004G034082F04AtanP3 = N3.frac (13508106535904196639906774731149876676285359185586353291716979249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_162d7312c209b9df
  have hBridge3 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge10 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13508106535904196639906774731149876676285359185586353291716979249 : Int) * (2381578087164878847249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04AtanP3 * (q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F04AtanP3 * (q11EdgeS004G034082F04AtanDown ^ 2)) = q11EdgeS004G034082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04AtanDown ^ 2) 3 q11EdgeS004G034082F04AtanP3 q11EdgeS004G034082F04AtanP4 q11EdgeS004G034082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92c4440ebe953fbb : q11EdgeS004G034082F04AtanP5 = N3.frac (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanP5_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP5 = N3.frac (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92c4440ebe953fbb
  have hBridge2 : q11EdgeS004G034082F04AtanP4 = N3.frac (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bc8358d57badd41c
  have hBridge3 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge10 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32170610524998114483097570994441110773491117553951066803688867772136068821535573736001 : Int) * (2381578087164878847249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04AtanP4 * (q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F04AtanP4 * (q11EdgeS004G034082F04AtanDown ^ 2)) = q11EdgeS004G034082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04AtanDown ^ 2) 4 q11EdgeS004G034082F04AtanP4 q11EdgeS004G034082F04AtanP5 q11EdgeS004G034082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0bf6e2fe51afb99 : q11EdgeS004G034082F04AtanP6 = N3.frac (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanP6_exact : (q11EdgeS004G034082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G034082F04AtanP6 = N3.frac (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0bf6e2fe51afb99
  have hBridge2 : q11EdgeS004G034082F04AtanP5 = N3.frac (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92c4440ebe953fbb
  have hBridge3 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48801414807 : Int) * (-48801414807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2381578087164878847249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F04AtanDown ^ 2) = (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanDown) := pow_two q11EdgeS004G034082F04AtanDown
  have hBridge10 : (q11EdgeS004G034082F04AtanDown ^ 2) = N3.frac (2381578087164878847249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76616821077051328347920742777159407230441454986979231179574738711905782186816817930302019913724685131111249 : Int) * (2381578087164878847249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F04AtanP5 * (q11EdgeS004G034082F04AtanDown ^ 2)) = N3.frac (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F04AtanP5 * (q11EdgeS004G034082F04AtanDown ^ 2)) = q11EdgeS004G034082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F04AtanDown ^ 2) 5 q11EdgeS004G034082F04AtanP5 q11EdgeS004G034082F04AtanP6 q11EdgeS004G034082F04AtanP5_exact hBridge19
def q11EdgeS004G034082F04AtanSeries : QI := ⟨((-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607 : Rat) / (5005 * 2 ^ 507)), ((-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G034082F04AtanShifted : QI := ⟨((31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033 : Rat) / (477313995361328125 * 2 ^ 507)), ((31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G034082F04AtanPositive : QI := ⟨((282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409 : Rat) / (477313995361328125 * 2 ^ 507)), ((282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G034082F04AtanValue : QI := ⟨((388774900745 : Rat) / 274877906944), ((777549801491 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3e930610b94aa754 : q11EdgeS004G034082F04AtanSeries.lo = N3.frac (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85b1587fdaf2f971 : q11EdgeS004G034082F04AtanSeries.hi = N3.frac (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanSeries_exact : atser q11EdgeS004G034082F04AtanRatio = q11EdgeS004G034082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082F04AtanRatio q11EdgeS004G034082F04AtanDown q11EdgeS004G034082F04AtanUp q11EdgeS004G034082F04AtanH0 q11EdgeS004G034082F04AtanP6 q11EdgeS004G034082F04AtanSeries
    q11EdgeS004G034082F04AtanDown_exact q11EdgeS004G034082F04AtanUp_exact q11EdgeS004G034082F04AtanH0_exact q11EdgeS004G034082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F04AtanDown = N3.frac (-48801414807) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082F04AtanUp = N3.frac (-97602829613) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082F04AtanH0 = N3.frac (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8aa04cccf047c5e9
  have hBridge7 : q11EdgeS004G034082F04AtanP6 = N3.frac (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0bf6e2fe51afb99
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-48801414807 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48801414806 rfl
  have hBridge11 : q11EdgeS004G034082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-48801414807 : Int) * (968327288548212965897879007845264523497861241554727595736719692634887991826754309369522382051077368112838753060865180653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-47255741677378921767358138663354361281860325026440286991437462481760711689120662732016868409945358102524478770427922599350044128971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanH0) = N3.frac (-47255741677378921767358138663354361281860325026440286991437462481760711689120662732016868409945358102524478770427922599350044128971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082F04AtanDown) = N3.frac (48801414807) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-48801414807) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (48801414807 : Int) * (182468942185337675306717062636855736041042614484257950101017817636617978297577274344736019223438851729020441095973776161496604001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) = N3.frac (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) / (13 : Rat)) = N3.frac (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-47255741677378921767358138663354361281860325026440286991437462481760711689120662732016868409945358102524478770427922599350044128971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanH0) - (((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) / (13 : Rat))) = N3.frac (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-47255741677378921767358138663354361281860325026440286991437462481760711689120662732016868409945358102524478770427922599350044128971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8904742536981164966008180327125797980756220606210058594467278071382474351493792248433901591036965420227695705706725948051363993774616842807 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-185668230276169710578390317682051349232400209451688897931244430740245596574449229981667800616024616271778694961187005531824023096363343077629385651531750217 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanH0) + (((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) / (13 : Rat))) = N3.frac (-185668230276169710578390317682051349232400209451688897931244430740245596574449229981667800616024616271778694961187005531824023096363343077629385651531750217) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-97602829613 : Int) * 549755813888 - (-48801414807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G034082F04AtanUp - q11EdgeS004G034082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-185668230276169710578390317682051349232400209451688897931244430740245596574449229981667800616024616271778694961187005531824023096363343077629385651531750217 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanH0) + (((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F04AtanUp - q11EdgeS004G034082F04AtanDown)) = N3.frac (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082F04AtanSeries.lo = N3.frac (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e930610b94aa754
  have hBridge53 : q11EdgeS004G034082F04AtanSeries.hi = N3.frac (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85b1587fdaf2f971
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanH0) - (((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) / (13 : Rat))) = q11EdgeS004G034082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082F04AtanDown * q11EdgeS004G034082F04AtanH0) + (((-q11EdgeS004G034082F04AtanDown) * q11EdgeS004G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F04AtanUp - q11EdgeS004G034082F04AtanDown)) = q11EdgeS004G034082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e6d6d4fb16e397a3 : q11EdgeS004G034082F04AtanShifted.lo = N3.frac (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d7ec1e584876127 : q11EdgeS004G034082F04AtanShifted.hi = N3.frac (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanShifted_exact : atanS q11EdgeS004G034082F04AtanReduced = q11EdgeS004G034082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082F04AtanReduced q11EdgeS004G034082F04AtanRatio q11EdgeS004G034082F04AtanIndex q11EdgeS004G034082F04AtanSeries q11EdgeS004G034082F04AtanShifted
    q11EdgeS004G034082F04AtanIndex_exact q11EdgeS004G034082F04AtanRatio_exact q11EdgeS004G034082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082F04AtanSeries.lo = N3.frac (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e930610b94aa754
  have hBridge9 : q11EdgeS004G034082F04AtanSeries.hi = N3.frac (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85b1587fdaf2f971
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-185668230276176567230143793179075175531252096316134080221111212485363336378564194486918450836055910376003793424560580857517417275343342627904592106500711607 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G034082F04AtanSeries.lo) = N3.frac (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-185668230274262441108867424479162568210047328914546352313075707521245342597041394831180382778048281793527623511522096621879853156471776046589976732103285577 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G034082F04AtanSeries.hi) = N3.frac (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082F04AtanShifted.lo = N3.frac (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6d6d4fb16e397a3
  have hBridge21 : q11EdgeS004G034082F04AtanShifted.hi = N3.frac (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d7ec1e584876127
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G034082F04AtanSeries.lo) = q11EdgeS004G034082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G034082F04AtanSeries.hi) = q11EdgeS004G034082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9c885177396be229 : q11EdgeS004G034082F04AtanPositive.lo = N3.frac (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c74d1e05e2619a6f : q11EdgeS004G034082F04AtanPositive.hi = N3.frac (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F04AtanPositive_exact : atanP q11EdgeS004G034082F04AtanMagnitude = q11EdgeS004G034082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082F04AtanMagnitude q11EdgeS004G034082F04AtanReduced q11EdgeS004G034082F04AtanShifted q11EdgeS004G034082F04AtanPositive
    q11EdgeS004G034082F04AtanReduced_exact q11EdgeS004G034082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F04AtanMagnitude = N3.frac (1668536881810991972789) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (1 : Int) * 263178893490000000000 < (1668536881810991972789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405357988320991972788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082F04AtanShifted.lo = N3.frac (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6d6d4fb16e397a3
  have hBridge24 : q11EdgeS004G034082F04AtanShifted.hi = N3.frac (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d7ec1e584876127
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (31286996830194663983296593521173728310579478284768911478364156289578680777978329190937785522955506256771667448757698678761122966481181409038483848873466595618210964226311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F04AtanShifted.hi) = N3.frac (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (31286996830012118690874251352556691874840412437721201617582711350454377738905152690631438403751460961422831864409609583253324560880583383802611078481569578481506636087033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F04AtanShifted.lo) = N3.frac (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082F04AtanPositive.lo = N3.frac (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c885177396be229
  have hBridge46 : q11EdgeS004G034082F04AtanPositive.hi = N3.frac (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c74d1e05e2619a6f
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F04AtanShifted.hi) = q11EdgeS004G034082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F04AtanShifted.lo) = q11EdgeS004G034082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082F04AtanValue_exact : atanI q11EdgeS004G034082F04AtanArgument = q11EdgeS004G034082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082F04AtanArgument q11EdgeS004G034082F04AtanMagnitude q11EdgeS004G034082F04AtanPositive q11EdgeS004G034082F04AtanValue
    q11EdgeS004G034082F04AtanMagnitude_exact q11EdgeS004G034082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F04AtanArgument = N3.frac (1668536881810991972789) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (0 : Int) * 263178893490000000000 ≤ (1668536881810991972789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1668536881810991972789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F04AtanPositive.lo = N3.frac (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c885177396be229
  have hBridge10 : q11EdgeS004G034082F04AtanPositive.hi = N3.frac (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c74d1e05e2619a6f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1555099602980 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133521049217085498730264839819049589890653681076494913835561141170903852290420609778742182173743032903552874089750934327747803933316159803676879418634372440225656428560384 rfl
  have hInt13 : (282859229548664072588602395029517982531019816609056047260348169104743926022486916748306544279831594322203441410805195939433175203274299485697624169499674465355705590300409 : Int) * 1099511627776 < ((1555099602980 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66470649910358227580965805110419816320824510335193797973079890290535962785328854908645108012916516736830278425610859561426175180601764906185294416629627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G034082F04AtanPositive.lo) = N3.frac (1555099602980) 1099511627776 := root129_rdn_cert (1555099602980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1555099602982 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134240022803243121552116241065642926741127140303451828091751566570933329068610425044851637468065530404267872296407871915004408688769288813478710008928971359772639003410431 rfl
  have hInt17 : (282859229548846617882024695693772237598315035680751104152187005000926672620603298405920090474414386940989213446086582783142889371451706480379366835461161106041720787616007 : Int) * 1099511627776 ≤ (1555099602982 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65751676324200604759114403863826479470351051108236883716889464890506486007139039642535652718594019236115280218953921974169570425148635896383463826335028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G034082F04AtanPositive.hi) = N3.frac (1555099602982) 1099511627776 := root129_rup_cert (1555099602982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082F04AtanValue.lo = N3.frac (388774900745) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G034082F04AtanValue.hi = N3.frac (777549801491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1555099602980 : Int) * 274877906944 = (388774900745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082F04AtanPositive.lo) = q11EdgeS004G034082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1555099602982 : Int) * 549755813888 = (777549801491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082F04AtanPositive.hi) = q11EdgeS004G034082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082F04 : EV := ⟨⟨((7388481351257 : Rat) / 1099511627776), ((7388481351275 : Rat) / 1099511627776)⟩, ⟨((4064556539363 : Rat) / 2199023255552), ((508069567421 : Rat) / 274877906944)⟩, ⟨((388774900745 : Rat) / 274877906944), ((777549801491 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G034082F04AtU_exact : edge q11EdgeS004G034082F04U q11EdgeS004G034082Y = q11EdgeS004G034082F04 := by
  refine q11Edge082_exact q11EdgeS004G034082F04U q11EdgeS004G034082Y q11EdgeS004G034082F04LogArgument q11EdgeS004G034082F04AtanArgument q11EdgeS004G034082F04LogValue q11EdgeS004G034082F04AtanValue q11EdgeS004G034082F04
    q11EdgeS004G034082F04LogArgument_exact q11EdgeS004G034082F04AtanArgument_exact q11EdgeS004G034082F04LogValue_exact q11EdgeS004G034082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F04U = N3.frac (1668536881810991972789) (266039101064644805000) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (266039101064644805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266039101064644804999 rfl
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (1668536881810991972789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1668536881810991972789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082F04LogValue.lo = N3.frac (4064556539363) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082F04LogValue.hi = N3.frac (508069567421) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4064556539363 : Int) * (2199023255552 : Int) = (4064556539363 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) = N3.frac (4064556539363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (508069567421 : Int) * (274877906944 : Int) = (508069567421 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) = N3.frac (508069567421) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082F04AtanValue.lo = N3.frac (388774900745) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G034082F04AtanValue.hi = N3.frac (777549801491) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4064556539363 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1865533283811 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) - (1 : Rat)) = N3.frac (1865533283811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1668536881810991972789 : Int) * (1865533283811 : Int) * (585026170127302768297624207360000 : Int) = (3112711088284626251632424326218879 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) - (1 : Rat))) = N3.frac (3112711088284626251632424326218879) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (388774900745 : Int) * (114262923852988821933129728 : Int) = (159870856554302619765703125 : Int) * 53207820212928961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.lo) = N3.frac (159870856554302619765703125) (114262923852988821933129728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3112711088284626251632424326218879 : Int) * 114262923852988821933129728 + (159870856554302619765703125 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (3931249873842655664832824326218879 : Int) * 585026170127302768297624207360000 * 114262923852988821933129728 := rfl
  have hBridge57 : ((q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.lo)) = N3.frac (3931249873842655664832824326218879) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((508069567421 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (233191660477 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) - (1 : Rat)) = N3.frac (233191660477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1668536881810991972789 : Int) * (233191660477 : Int) * (73128271265912846037203025920000 : Int) = (389088886036621117005184910760353 : Int) * 266039101064644805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) - (1 : Rat))) = N3.frac (389088886036621117005184910760353) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (777549801491 : Int) * (228525847705977643866259456 : Int) = (319741713109016456552484375 : Int) * 53207820212928961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.hi) = N3.frac (319741713109016456552484375) (228525847705977643866259456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((389088886036621117005184910760353 : Int) * 228525847705977643866259456 + (319741713109016456552484375 : Int) * 73128271265912846037203025920000) * (73128271265912846037203025920000 : Int) = (491406234231506383101979910760353 : Int) * 73128271265912846037203025920000 * 228525847705977643866259456 := rfl
  have hBridge77 : ((q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.hi)) = N3.frac (491406234231506383101979910760353) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7388481351257 : Int) * 585026170127302768297624207360000 ≤ (3931249873842655664832824326218879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51448922618868698363719900463104 rfl
  have hInt80 : (3931249873842655664832824326218879 : Int) * 1099511627776 < ((7388481351257 : Int)+1) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533577247508434069933904306896895 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.lo))) = N3.frac (7388481351257) 1099511627776 := root129_rdn_cert (7388481351257 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (73128271265912846037203025920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7388481351275 : Int)-1) * 73128271265912846037203025920000 < (491406234231506383101979910760353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54544444923262863683697852284927 rfl
  have hInt84 : (491406234231506383101979910760353 : Int) * 1099511627776 ≤ (7388481351275 : Int) * 73128271265912846037203025920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18583826342649982353505173635072 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.hi))) = N3.frac (7388481351275) 1099511627776 := root129_rup_cert (7388481351275 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082F04.g.lo = N3.frac (7388481351257) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7388481351257 : Int) * 1099511627776 = (7388481351257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.lo))) = q11EdgeS004G034082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082F04.g.hi = N3.frac (7388481351275) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7388481351275 : Int) * 1099511627776 = (7388481351275 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F04AtanValue.hi))) = q11EdgeS004G034082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082F04.l.lo = N3.frac (4064556539363) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4064556539363 : Int) * 2199023255552 = (4064556539363 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.lo) = q11EdgeS004G034082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082F04.l.hi = N3.frac (508069567421) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (508069567421 : Int) * 274877906944 = (508069567421 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F04LogValue.hi) = q11EdgeS004G034082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082F04.a.lo = N3.frac (388774900745) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (388774900745 : Int) * 274877906944 = (388774900745 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G034082F04AtanValue.lo = q11EdgeS004G034082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082F04.a.hi = N3.frac (777549801491) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (777549801491 : Int) * 549755813888 = (777549801491 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G034082F04AtanValue.hi = q11EdgeS004G034082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082F04_exact : edge (q11EdgeS004G034082X + frequencyEdge 4) q11EdgeS004G034082Y = q11EdgeS004G034082F04 := by
  rw [q11EdgeS004G034082F04U_exact]
  exact q11EdgeS004G034082F04AtU_exact

end Li2Lean.P0.Q11Data
end
