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
def q11EdgeS004G034082F02U : Rat := ((1136458679681702362789 : Rat) / 266039101064644805000)
def q11EdgeS004G034082F02LogArgument : Rat := ((1360801460602498939217549502894105371858521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082F02AtanArgument : Rat := ((1136458679681702362789 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082F02U_exact : q11EdgeS004G034082X + frequencyEdge 2 = q11EdgeS004G034082F02U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 2 + (5 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (1136458679681702362789 : Int) * 266039101064644805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G034082X + frequencyEdge 2) = N3.frac (1136458679681702362789) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082F02U = N3.frac (1136458679681702362789) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1136458679681702362789 : Int) * 266039101064644805000 = (1136458679681702362789 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X + frequencyEdge 2) = q11EdgeS004G034082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082F02LogArgument_exact : q11EdgeS004G034082F02U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082F02LogArgument := by
  have hBridge1 : q11EdgeS004G034082F02U = N3.frac (1136458679681702362789) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1136458679681702362789 : Int) * (1136458679681702362789 : Int) * (70776803295284292617219560813488025000000 : Int) = (1291538330623878174837449502894105371858521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082F02U * q11EdgeS004G034082F02U) = N3.frac (1291538330623878174837449502894105371858521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02U ^ 2) = (q11EdgeS004G034082F02U * q11EdgeS004G034082F02U) := pow_two q11EdgeS004G034082F02U
  have hBridge8 : (q11EdgeS004G034082F02U ^ 2) = N3.frac (1291538330623878174837449502894105371858521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1291538330623878174837449502894105371858521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (1360801460602498939217549502894105371858521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082F02U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (1360801460602498939217549502894105371858521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082F02LogArgument = N3.frac (1360801460602498939217549502894105371858521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1360801460602498939217549502894105371858521 : Int) * 70776803295284292617219560813488025000000 = (1360801460602498939217549502894105371858521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082F02U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082F02AtanArgument_exact : q11EdgeS004G034082F02U / q11EdgeS004G034082Y = q11EdgeS004G034082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G034082F02U = N3.frac (1136458679681702362789) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1136458679681702362789 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (1136458679681702362789 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082F02U / q11EdgeS004G034082Y) = N3.frac (1136458679681702362789) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082F02AtanArgument = N3.frac (1136458679681702362789) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1136458679681702362789 : Int) * 263178893490000000000 = (1136458679681702362789 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082F02U / q11EdgeS004G034082Y) = q11EdgeS004G034082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082F02LogK : Int := 4
def q11EdgeS004G034082F02LogDown : Rat := ((660622972219 : Rat) / 549755813888)
def q11EdgeS004G034082F02LogUp : Rat := ((1321245944439 : Rat) / 1099511627776)
def q11EdgeS004G034082F02LogY : Rat := ((110867158331 : Rat) / 1210378786107)
theorem q11EdgeS004G034082F02LogK_exact : logRed q11EdgeS004G034082F02LogArgument = q11EdgeS004G034082F02LogK := by
  have hBridge1 : q11EdgeS004G034082F02LogArgument = N3.frac (1360801460602498939217549502894105371858521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18769494926421818089752602797186562483881 : Int) * 1360801460602498939217549502894105371858521 + (-360874678163767574386670122148358789434043 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082F02LogArgument.num = (1360801460602498939217549502894105371858521 : Int) ∧ q11EdgeS004G034082F02LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (18769494926421818089752602797186562483881) (-360874678163767574386670122148358789434043) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1360801460602498939217549502894105371858521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1360801460602498939217549502894105371858521 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1360801460602498939217549502894105371858521 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1132428852724548681875512973015808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1360801460602498939217549502894105371858521 : Int) * 1 * (1132428852724548681875512973015808400000000 : Int) = (1360801460602498939217549502894105371858521 : Int) * 70776803295284292617219560813488025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082F02LogArgument / pow2z (4 : Int)) = N3.frac (1360801460602498939217549502894105371858521) (1132428852724548681875512973015808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1132428852724548681875512973015808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132428852724548681875512973015808399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1360801460602498939217549502894105371858521 : Int) * 3 ≤ (4 : Int) * 1132428852724548681875512973015808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447311029090697909849403383380917484424437 rfl
  have hBridge42 : (q11EdgeS004G034082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1132428852724548681875512973015808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132428852724548681875512973015808399999999 rfl
  have hInt45 : (2 : Int) * 1132428852724548681875512973015808400000000 ≤ (1360801460602498939217549502894105371858521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1817546676358399453901622562650699315575563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G034082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1360801460602498939217549502894105371858521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G034082F02LogDown_exact : rdn (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK) = q11EdgeS004G034082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogArgument = N3.frac (1360801460602498939217549502894105371858521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1132428852724548681875512973015808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1360801460602498939217549502894105371858521 : Int) * 1 * (1132428852724548681875512973015808400000000 : Int) = (1360801460602498939217549502894105371858521 : Int) * 70776803295284292617219560813488025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK) = N3.frac (1360801460602498939217549502894105371858521) (1132428852724548681875512973015808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1132428852724548681875512973015808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1321245944438 : Int) * 1132428852724548681875512973015808400000000 ≤ (1360801460602498939217549502894105371858521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124809700480986534964441805374527885879296 rfl
  have hInt18 : (1360801460602498939217549502894105371858521 : Int) * 1099511627776 < ((1321245944438 : Int)+1) * 1132428852724548681875512973015808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007619152243562146911071167641280514120703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK)) = N3.frac (1321245944438) 1099511627776 := root129_rdn_cert (1321245944438 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F02LogDown = N3.frac (660622972219) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1321245944438 : Int) * 549755813888 = (660622972219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK)) = q11EdgeS004G034082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F02LogUp_exact : rup (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK) = q11EdgeS004G034082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogArgument = N3.frac (1360801460602498939217549502894105371858521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1132428852724548681875512973015808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1360801460602498939217549502894105371858521 : Int) * 1 * (1132428852724548681875512973015808400000000 : Int) = (1360801460602498939217549502894105371858521 : Int) * 70776803295284292617219560813488025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK) = N3.frac (1360801460602498939217549502894105371858521) (1132428852724548681875512973015808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1132428852724548681875512973015808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1321245944439 : Int)-1) * 1132428852724548681875512973015808400000000 < (1360801460602498939217549502894105371858521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124809700480986534964441805374527885879295 rfl
  have hInt18 : (1360801460602498939217549502894105371858521 : Int) * 1099511627776 ≤ (1321245944439 : Int) * 1132428852724548681875512973015808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1007619152243562146911071167641280514120704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK)) = N3.frac (1321245944439) 1099511627776 := root129_rup_cert (1321245944439 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F02LogUp = N3.frac (1321245944439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1321245944439 : Int) * 1099511627776 = (1321245944439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082F02LogArgument / pow2z q11EdgeS004G034082F02LogK)) = q11EdgeS004G034082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F02LogY_exact : logCoordinate q11EdgeS004G034082F02LogDown = q11EdgeS004G034082F02LogY := by
  have hBridge1 : q11EdgeS004G034082F02LogDown = N3.frac (660622972219) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((660622972219 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (110867158331 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082F02LogDown - (1 : Rat)) = N3.frac (110867158331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((660622972219 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1210378786107 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082F02LogDown + (1 : Rat)) = N3.frac (1210378786107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110867158331 : Int) * 549755813888 * (1210378786107 : Int) = (110867158331 : Int) * 549755813888 * (1210378786107 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082F02LogDown - (1 : Rat)) / (q11EdgeS004G034082F02LogDown + (1 : Rat))) = N3.frac (110867158331) (1210378786107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082F02LogDown = ((q11EdgeS004G034082F02LogDown - (1 : Rat)) / (q11EdgeS004G034082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082F02LogDown = N3.frac (110867158331) (1210378786107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt23 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110867158331 : Int) * 1210378786107 = (110867158331 : Int) * 1210378786107 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082F02LogDown = q11EdgeS004G034082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082F02LogH0 : Rat := ((868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556 : Rat) / 866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955)
def q11EdgeS004G034082F02LogH1 : Rat := ((198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641 : Rat) / 591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795)
def q11EdgeS004G034082F02LogH2 : Rat := ((81191243601800364203661441950094920894280531421403424807097887211047984416 : Rat) / 403522071991261088877690243519423476101510059381991283786720965457657693955)
def q11EdgeS004G034082F02LogH3 : Rat := ((7921378875260424288880227976532524870008156854125 : Rat) / 55087705530446090731688380089715179396535727637759)
def q11EdgeS004G034082F02LogH4 : Rat := ((600955874281626763804444 : Rat) / 5371728288145467806123313)
def q11EdgeS004G034082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F02LogP1 : Rat := ((12291526796391022705561 : Rat) / 1465016805857854856215449)
def q11EdgeS004G034082F02LogP2 : Rat := ((151081630986398557742647798181376244500324721 : Rat) / 2146274241445951586948897925573318677787106271601)
def q11EdgeS004G034082F02LogP3 : Rat := ((1857023915711778132138378860576784604234390173399734334948472473481 : Rat) / 3144327833698138354891092806644858255336442021158373639896527003566163849)
def q11EdgeS004G034082F02LogP4 : Rat := ((22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841 : Rat) / 4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201)
def q11EdgeS004G034082F02LogP5 : Rat := ((280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801 : Rat) / 6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249)
def q11EdgeS004G034082F02LogP6 : Rat := ((3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361 : Rat) / 9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801)
theorem q11EdgeS004G034082F02LogH6_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 6 0 = q11EdgeS004G034082F02LogH6 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082F02LogH5_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 5 1 = q11EdgeS004G034082F02LogH5 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12291526796391022705561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1465016805857854856215449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH6)) = q11EdgeS004G034082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 5 0 q11EdgeS004G034082F02LogH6 q11EdgeS004G034082F02LogH5 q11EdgeS004G034082F02LogH6_exact hBridge32
theorem q11EdgeS004G034082F02LogH4_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 4 2 = q11EdgeS004G034082F02LogH4 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH4 = N3.frac (600955874281626763804444) (5371728288145467806123313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16115184864436403418369939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12291526796391022705561 : Int) * (1 : Int) * (16115184864436403418369939 : Int) = (12291526796391022705561 : Int) * 1465016805857854856215449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH5) = N3.frac (12291526796391022705561) (16115184864436403418369939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16115184864436403418369939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5371728288145467806123313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16115184864436403418369939 + (12291526796391022705561 : Int) * 9) * (5371728288145467806123313 : Int) = (600955874281626763804444 : Int) * 9 * 16115184864436403418369939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH5)) = N3.frac (600955874281626763804444) (5371728288145467806123313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5371728288145467806123313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5371728288145467806123313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (600955874281626763804444 : Int) * 5371728288145467806123313 = (600955874281626763804444 : Int) * 5371728288145467806123313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH5)) = q11EdgeS004G034082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 4 1 q11EdgeS004G034082F02LogH5 q11EdgeS004G034082F02LogH4 q11EdgeS004G034082F02LogH5_exact hBridge32
theorem q11EdgeS004G034082F02LogH3_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 3 3 = q11EdgeS004G034082F02LogH3 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH3 = N3.frac (7921378875260424288880227976532524870008156854125) (55087705530446090731688380089715179396535727637759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F02LogH4 = N3.frac (600955874281626763804444) (5371728288145467806123313) := rfl
  have hInt19 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5371728288145467806123313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7869672218635155818812625727102168485219389662537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12291526796391022705561 : Int) * (600955874281626763804444 : Int) * (7869672218635155818812625727102168485219389662537 : Int) = (7386665232181210009657464204336626398395313084 : Int) * 1465016805857854856215449 * 5371728288145467806123313 := rfl
  have hBridge23 : ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH4) = N3.frac (7386665232181210009657464204336626398395313084) (7869672218635155818812625727102168485219389662537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7869672218635155818812625727102168485219389662537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55087705530446090731688380089715179396535727637759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7869672218635155818812625727102168485219389662537 + (7386665232181210009657464204336626398395313084 : Int) * 7) * (55087705530446090731688380089715179396535727637759 : Int) = (7921378875260424288880227976532524870008156854125 : Int) * 7 * 7869672218635155818812625727102168485219389662537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH4)) = N3.frac (7921378875260424288880227976532524870008156854125) (55087705530446090731688380089715179396535727637759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55087705530446090731688380089715179396535727637759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55087705530446090731688380089715179396535727637759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7921378875260424288880227976532524870008156854125 : Int) * 55087705530446090731688380089715179396535727637759 = (7921378875260424288880227976532524870008156854125 : Int) * 55087705530446090731688380089715179396535727637759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH4)) = q11EdgeS004G034082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 3 2 q11EdgeS004G034082F02LogH4 q11EdgeS004G034082F02LogH3 q11EdgeS004G034082F02LogH4_exact hBridge32
theorem q11EdgeS004G034082F02LogH2_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 2 4 = q11EdgeS004G034082F02LogH2 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH2 = N3.frac (81191243601800364203661441950094920894280531421403424807097887211047984416) (403522071991261088877690243519423476101510059381991283786720965457657693955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F02LogH3 = N3.frac (7921378875260424288880227976532524870008156854125) (55087705530446090731688380089715179396535727637759) := rfl
  have hInt19 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55087705530446090731688380089715179396535727637759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80704414398252217775538048703884695220302011876398256757344193091531538791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12291526796391022705561 : Int) * (7921378875260424288880227976532524870008156854125 : Int) * (80704414398252217775538048703884695220302011876398256757344193091531538791 : Int) = (97365840709629285624678649242045134795703909001033609950738823903289125 : Int) * 1465016805857854856215449 * 55087705530446090731688380089715179396535727637759 := rfl
  have hBridge23 : ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH3) = N3.frac (97365840709629285624678649242045134795703909001033609950738823903289125) (80704414398252217775538048703884695220302011876398256757344193091531538791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80704414398252217775538048703884695220302011876398256757344193091531538791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403522071991261088877690243519423476101510059381991283786720965457657693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80704414398252217775538048703884695220302011876398256757344193091531538791 + (97365840709629285624678649242045134795703909001033609950738823903289125 : Int) * 5) * (403522071991261088877690243519423476101510059381991283786720965457657693955 : Int) = (81191243601800364203661441950094920894280531421403424807097887211047984416 : Int) * 5 * 80704414398252217775538048703884695220302011876398256757344193091531538791 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH3)) = N3.frac (81191243601800364203661441950094920894280531421403424807097887211047984416) (403522071991261088877690243519423476101510059381991283786720965457657693955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403522071991261088877690243519423476101510059381991283786720965457657693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403522071991261088877690243519423476101510059381991283786720965457657693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81191243601800364203661441950094920894280531421403424807097887211047984416 : Int) * 403522071991261088877690243519423476101510059381991283786720965457657693955 = (81191243601800364203661441950094920894280531421403424807097887211047984416 : Int) * 403522071991261088877690243519423476101510059381991283786720965457657693955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH3)) = q11EdgeS004G034082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 2 3 q11EdgeS004G034082F02LogH3 q11EdgeS004G034082F02LogH2 q11EdgeS004G034082F02LogH3_exact hBridge32
theorem q11EdgeS004G034082F02LogH1_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 1 5 = q11EdgeS004G034082F02LogH1 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH1 = N3.frac (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641) (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F02LogH2 = N3.frac (81191243601800364203661441950094920894280531421403424807097887211047984416) (403522071991261088877690243519423476101510059381991283786720965457657693955) := rfl
  have hInt19 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403522071991261088877690243519423476101510059381991283786720965457657693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12291526796391022705561 : Int) * (81191243601800364203661441950094920894280531421403424807097887211047984416 : Int) * (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) = (997964346363840350192902023983101087169330095016146006989540851841324848064885214612540084537376 : Int) * 1465016805857854856215449 * 403522071991261088877690243519423476101510059381991283786720965457657693955 := rfl
  have hBridge23 : ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH2) = N3.frac (997964346363840350192902023983101087169330095016146006989540851841324848064885214612540084537376) (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 + (997964346363840350192902023983101087169330095016146006989540851841324848064885214612540084537376 : Int) * 3) * (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) = (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641 : Int) * 3 * 591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH2)) = N3.frac (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641) (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641 : Int) * 591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 = (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641 : Int) * 591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH2)) = q11EdgeS004G034082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 1 4 q11EdgeS004G034082F02LogH2 q11EdgeS004G034082F02LogH1 q11EdgeS004G034082F02LogH2_exact hBridge32
theorem q11EdgeS004G034082F02LogH0_exact : hsum (q11EdgeS004G034082F02LogY ^ 2) 0 6 = q11EdgeS004G034082F02LogH0 := by
  have hBridge1 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt2 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge6 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge8 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F02LogH0 = N3.frac (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556) (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F02LogH1 = N3.frac (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641) (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795) := rfl
  have hInt19 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12291526796391022705561 : Int) * (198053503346957399482272281319488805155435185908770068336107565108906766920413909950261036079507641 : Int) * (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) = (2434379943508245977531388124049513693687676764268218337894441565513081821484398661184886015196720645104256350092592691601 : Int) * 1465016805857854856215449 * 591166617001780677396238137886517112204797567441261766987354072771196326217047074206945487984910795 := rfl
  have hBridge23 : ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH1) = N3.frac (2434379943508245977531388124049513693687676764268218337894441565513081821484398661184886015196720645104256350092592691601) (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 + (2434379943508245977531388124049513693687676764268218337894441565513081821484398661184886015196720645104256350092592691601 : Int) * 1) * (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) = (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556 : Int) * 1 * 866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH1)) = N3.frac (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556) (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556 : Int) * 866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 = (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556 : Int) * 866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F02LogY ^ 2) * q11EdgeS004G034082F02LogH1)) = q11EdgeS004G034082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 0 5 q11EdgeS004G034082F02LogH1 q11EdgeS004G034082F02LogH0 q11EdgeS004G034082F02LogH1_exact hBridge32
theorem q11EdgeS004G034082F02LogP0_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F02LogP0 := by
  have hBridge1 : q11EdgeS004G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082F02LogP1_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F02LogP1 := by
  have hBridge1 : q11EdgeS004G034082F02LogP1 = N3.frac (12291526796391022705561) (1465016805857854856215449) := rfl
  have hBridge2 : q11EdgeS004G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt4 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge8 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge10 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12291526796391022705561 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1 * 1465016805857854856215449 := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogP0 * (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12291526796391022705561 : Int) * 1465016805857854856215449 = (12291526796391022705561 : Int) * 1465016805857854856215449 := rfl
  have hBridge19 : (q11EdgeS004G034082F02LogP0 * (q11EdgeS004G034082F02LogY ^ 2)) = q11EdgeS004G034082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 0 q11EdgeS004G034082F02LogP0 q11EdgeS004G034082F02LogP1 q11EdgeS004G034082F02LogP0_exact hBridge19
theorem q11EdgeS004G034082F02LogP2_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F02LogP2 := by
  have hBridge1 : q11EdgeS004G034082F02LogP2 = N3.frac (151081630986398557742647798181376244500324721) (2146274241445951586948897925573318677787106271601) := rfl
  have hBridge2 : q11EdgeS004G034082F02LogP1 = N3.frac (12291526796391022705561) (1465016805857854856215449) := rfl
  have hBridge3 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt4 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge8 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge10 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge9.trans hBridge8
  have hInt11 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2146274241445951586948897925573318677787106271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12291526796391022705561 : Int) * (12291526796391022705561 : Int) * (2146274241445951586948897925573318677787106271601 : Int) = (151081630986398557742647798181376244500324721 : Int) * 1465016805857854856215449 * 1465016805857854856215449 := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogP1 * (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (151081630986398557742647798181376244500324721) (2146274241445951586948897925573318677787106271601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2146274241445951586948897925573318677787106271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146274241445951586948897925573318677787106271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151081630986398557742647798181376244500324721 : Int) * 2146274241445951586948897925573318677787106271601 = (151081630986398557742647798181376244500324721 : Int) * 2146274241445951586948897925573318677787106271601 := rfl
  have hBridge19 : (q11EdgeS004G034082F02LogP1 * (q11EdgeS004G034082F02LogY ^ 2)) = q11EdgeS004G034082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 1 q11EdgeS004G034082F02LogP1 q11EdgeS004G034082F02LogP2 q11EdgeS004G034082F02LogP1_exact hBridge19
theorem q11EdgeS004G034082F02LogP3_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F02LogP3 := by
  have hBridge1 : q11EdgeS004G034082F02LogP3 = N3.frac (1857023915711778132138378860576784604234390173399734334948472473481) (3144327833698138354891092806644858255336442021158373639896527003566163849) := rfl
  have hBridge2 : q11EdgeS004G034082F02LogP2 = N3.frac (151081630986398557742647798181376244500324721) (2146274241445951586948897925573318677787106271601) := rfl
  have hBridge3 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt4 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge8 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge10 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge9.trans hBridge8
  have hInt11 : (2146274241445951586948897925573318677787106271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3144327833698138354891092806644858255336442021158373639896527003566163849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151081630986398557742647798181376244500324721 : Int) * (12291526796391022705561 : Int) * (3144327833698138354891092806644858255336442021158373639896527003566163849 : Int) = (1857023915711778132138378860576784604234390173399734334948472473481 : Int) * 2146274241445951586948897925573318677787106271601 * 1465016805857854856215449 := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogP2 * (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (1857023915711778132138378860576784604234390173399734334948472473481) (3144327833698138354891092806644858255336442021158373639896527003566163849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3144327833698138354891092806644858255336442021158373639896527003566163849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3144327833698138354891092806644858255336442021158373639896527003566163849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1857023915711778132138378860576784604234390173399734334948472473481 : Int) * 3144327833698138354891092806644858255336442021158373639896527003566163849 = (1857023915711778132138378860576784604234390173399734334948472473481 : Int) * 3144327833698138354891092806644858255336442021158373639896527003566163849 := rfl
  have hBridge19 : (q11EdgeS004G034082F02LogP2 * (q11EdgeS004G034082F02LogY ^ 2)) = q11EdgeS004G034082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 2 q11EdgeS004G034082F02LogP2 q11EdgeS004G034082F02LogP3 q11EdgeS004G034082F02LogP2_exact hBridge19
theorem q11EdgeS004G034082F02LogP4_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F02LogP4 := by
  have hBridge1 : q11EdgeS004G034082F02LogP4 = N3.frac (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841) (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201) := rfl
  have hBridge2 : q11EdgeS004G034082F02LogP3 = N3.frac (1857023915711778132138378860576784604234390173399734334948472473481) (3144327833698138354891092806644858255336442021158373639896527003566163849) := rfl
  have hBridge3 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt4 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge8 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge10 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge9.trans hBridge8
  have hInt11 : (3144327833698138354891092806644858255336442021158373639896527003566163849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1857023915711778132138378860576784604234390173399734334948472473481 : Int) * (12291526796391022705561 : Int) * (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 : Int) = (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841 : Int) * 3144327833698138354891092806644858255336442021158373639896527003566163849 * 1465016805857854856215449 := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogP3 * (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841) (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841 : Int) * 4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 = (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841 : Int) * 4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 := rfl
  have hBridge19 : (q11EdgeS004G034082F02LogP3 * (q11EdgeS004G034082F02LogY ^ 2)) = q11EdgeS004G034082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 3 q11EdgeS004G034082F02LogP3 q11EdgeS004G034082F02LogP4 q11EdgeS004G034082F02LogP3_exact hBridge19
theorem q11EdgeS004G034082F02LogP5_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F02LogP5 := by
  have hBridge1 : q11EdgeS004G034082F02LogP5 = N3.frac (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801) (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249) := rfl
  have hBridge2 : q11EdgeS004G034082F02LogP4 = N3.frac (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841) (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201) := rfl
  have hBridge3 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt4 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge8 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge10 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge9.trans hBridge8
  have hInt11 : (4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22825659221510304839798814447082399846974444597995582859904064740270289600980674443727841 : Int) * (12291526796391022705561 : Int) * (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 : Int) = (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801 : Int) * 4606493119494394888801855619894938536660760265776065716784577190424906438054912266547627179103201 * 1465016805857854856215449 := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogP4 * (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801) (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801 : Int) * 6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 = (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801 : Int) * 6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 := rfl
  have hBridge19 : (q11EdgeS004G034082F02LogP4 * (q11EdgeS004G034082F02LogY ^ 2)) = q11EdgeS004G034082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 4 q11EdgeS004G034082F02LogP4 q11EdgeS004G034082F02LogP5 q11EdgeS004G034082F02LogP4_exact hBridge19
theorem q11EdgeS004G034082F02LogP6_exact : (q11EdgeS004G034082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F02LogP6 := by
  have hBridge1 : q11EdgeS004G034082F02LogP6 = N3.frac (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361) (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801) := rfl
  have hBridge2 : q11EdgeS004G034082F02LogP5 = N3.frac (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801) (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249) := rfl
  have hBridge3 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hInt4 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge8 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge10 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge9.trans hBridge8
  have hInt11 : (6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (280562201966483762553523963432445246835091059554348914318882659551757890332775899193433618222588425034561223801 : Int) * (12291526796391022705561 : Int) * (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 : Int) = (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361 : Int) * 6748589836127864108082144054571977040385356598384914473306648871012130853631501045623838499945275418079487431104661552249 * 1465016805857854856215449 := rfl
  have hBridge15 : (q11EdgeS004G034082F02LogP5 * (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361) (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361 : Int) * 9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 = (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361 : Int) * 9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 := rfl
  have hBridge19 : (q11EdgeS004G034082F02LogP5 * (q11EdgeS004G034082F02LogY ^ 2)) = q11EdgeS004G034082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02LogY ^ 2) 5 q11EdgeS004G034082F02LogP5 q11EdgeS004G034082F02LogP6 q11EdgeS004G034082F02LogP5_exact hBridge19
def q11EdgeS004G034082F02LogPositive : QI := ⟨((3250483811193 : Rat) / 1099511627776), ((3250483811195 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082F02LogPositive_exact : logPos q11EdgeS004G034082F02LogArgument q11EdgeS004G034082F02LogK = q11EdgeS004G034082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082F02LogArgument q11EdgeS004G034082F02LogK q11EdgeS004G034082F02LogDown q11EdgeS004G034082F02LogUp q11EdgeS004G034082F02LogY q11EdgeS004G034082F02LogH0 q11EdgeS004G034082F02LogP6 q11EdgeS004G034082F02LogPositive
    q11EdgeS004G034082F02LogDown_exact q11EdgeS004G034082F02LogUp_exact q11EdgeS004G034082F02LogY_exact q11EdgeS004G034082F02LogH0_exact q11EdgeS004G034082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F02LogDown = N3.frac (660622972219) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082F02LogUp = N3.frac (1321245944439) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082F02LogY = N3.frac (110867158331) (1210378786107) := rfl
  have hBridge7 : q11EdgeS004G034082F02LogH0 = N3.frac (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556) (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955) := rfl
  have hBridge8 : q11EdgeS004G034082F02LogP6 = N3.frac (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361) (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (660622972219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660622972218 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1210378786107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210378786106 rfl
  have hInt15 : (0 : Int) * 1210378786107 ≤ (110867158331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110867158331 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110867158331 : Int) * (868503408913250806514739875127453233876475106890332242412247713345403208037527032849577493508173732631971810008524158563556 : Int) * (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) = (96288504946998613809783112021034526484981138571790613772712940609057519156531841340626746079224821858364080012943698347104312578385036 : Int) * 1210378786107 * 866069028969742560537208487003403720182787430126064024074353271779890126216042634188392607492977011986867553658431565871955 := rfl
  have hBridge21 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0) = N3.frac (96288504946998613809783112021034526484981138571790613772712940609057519156531841340626746079224821858364080012943698347104312578385036) (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (96288504946998613809783112021034526484981138571790613772712940609057519156531841340626746079224821858364080012943698347104312578385036 : Int) * (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) = (192577009893997227619566224042069052969962277143581227545425881218115038313063682681253492158449643716728160025887396694208625156770072 : Int) * 1 * 1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) = N3.frac (192577009893997227619566224042069052969962277143581227545425881218115038313063682681253492158449643716728160025887396694208625156770072) (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11966769987725764615249058798677675898062454502264020706166987836043918334109336463111747258861462167797352150045720897105955420791851174549834003014542529707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110867158331 : Int) * (3448537823525505252616627376233478925532558720279763277186797990060949928978159951790635664368290529874596586334120426259166248257361 : Int) * (11966769987725764615249058798677675898062454502264020706166987836043918334109336463111747258861462167797352150045720897105955420791851174549834003014542529707 : Int) = (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * 1210378786107 * 9886797525768827610625186754009071764567000452580099712472089846103271608873262589519896097867360743156270544986237018196077388822370597914494801 := rfl
  have hBridge31 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) = N3.frac (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491) (11966769987725764615249058798677675898062454502264020706166987836043918334109336463111747258861462167797352150045720897105955420791851174549834003014542529707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1210378786107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (110867158331 : Int) * (110867158331 : Int) * (1465016805857854856215449 : Int) = (12291526796391022705561 : Int) * 1210378786107 * 1210378786107 := rfl
  have hBridge36 : (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) = N3.frac (12291526796391022705561) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082F02LogY ^ 2) = (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogY) := pow_two q11EdgeS004G034082F02LogY
  have hBridge38 : (q11EdgeS004G034082F02LogY ^ 2) = N3.frac (12291526796391022705561) (1465016805857854856215449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1465016805857854856215449 - (12291526796391022705561 : Int) * 1) * (1465016805857854856215449 : Int) = (1452725279061463833509888 : Int) * 1 * 1465016805857854856215449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2)) = N3.frac (1452725279061463833509888) (1465016805857854856215449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11966769987725764615249058798677675898062454502264020706166987836043918334109336463111747258861462167797352150045720897105955420791851174549834003014542529707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1465016805857854856215449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11866368495140668161246304371428441457282328560068535012923920867220550581985701204366131372390696744193703850038720566068479521285997309386704111111696809984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1452725279061463833509888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * 1465016805857854856215449 * (11866368495140668161246304371428441457282328560068535012923920867220550581985701204366131372390696744193703850038720566068479521285997309386704111111696809984 : Int) = (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * 11966769987725764615249058798677675898062454502264020706166987836043918334109336463111747258861462167797352150045720897105955420791851174549834003014542529707 * (1452725279061463833509888 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))) = N3.frac (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491) (11866368495140668161246304371428441457282328560068535012923920867220550581985701204366131372390696744193703850038720566068479521285997309386704111111696809984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11866368495140668161246304371428441457282328560068535012923920867220550581985701204366131372390696744193703850038720566068479521285997309386704111111696809984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * (5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 : Int) = (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * 1 * 11866368495140668161246304371428441457282328560068535012923920867220550581985701204366131372390696744193703850038720566068479521285997309386704111111696809984 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2)))) = N3.frac (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491) (5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G034082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G034082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G034082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1321245944439 : Int) * 549755813888 - (660622972219 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G034082F02LogUp - q11EdgeS004G034082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1321245944438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (660622972219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1321245944438 : Int) = (1 : Int) * 1099511627776 * (660622972219 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082F02LogUp - q11EdgeS004G034082F02LogDown) / q11EdgeS004G034082F02LogDown) = N3.frac (1) (1321245944438) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((192577009893997227619566224042069052969962277143581227545425881218115038313063682681253492158449643716728160025887396694208625156770072 : Int) * 5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 - (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * 1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185) * (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) = (59948890808353129913929027648174148134242530109660583626782236300865974846595936172657126339242474445537498057037064998559578438127847890973731278086398611267 : Int) * 1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 * 5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) = N3.frac (59948890808353129913929027648174148134242530109660583626782236300865974846595936172657126339242474445537498057037064998559578438127847890973731278086398611267) (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59948890808353129913929027648174148134242530109660583626782236300865974846595936172657126339242474445537498057037064998559578438127847890973731278086398611267 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560) * (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 : Int) = (92002322774551945103509596414040265184514805198147719298786780323245887661705773316580284618054709076987880621953341549151594051675311667256873384216837778626513572290620883 : Int) * 326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogK : Rat) * L2.lo)) = N3.frac (92002322774551945103509596414040265184514805198147719298786780323245887661705773316580284618054709076987880621953341549151594051675311667256873384216837778626513572290620883) (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((192577009893997227619566224042069052969962277143581227545425881218115038313063682681253492158449643716728160025887396694208625156770072 : Int) * 5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 + (382329588891244327458619779364106214459969946136811255867068173026999900116284864416215731164654641271414785311857040165696194485600094823224491 : Int) * 1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185) * (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) = (59948890808395186168707064524194596309972581793251180320857285539011352345628906161669917674328258175965610067576920624943882712546074472367147288516953305277 : Int) * 1048271579969265217255320370305557880812090145831603455440879337408027270263208700798305301406882028296320737822477085605628101894929185 * 5933184247570334080623152185714220728641164280034267506461960433610275290992850602183065686195348372096851925019360283034239760642998654693352055555848404992 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) = N3.frac (59948890808395186168707064524194596309972581793251180320857285539011352345628906161669917674328258175965610067576920624943882712546074472367147288516953305277) (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1321245944438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((59948890808395186168707064524194596309972581793251180320857285539011352345628906161669917674328258175965610067576920624943882712546074472367147288516953305277 : Int) * 1321245944438 + (1 : Int) * 326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560) * (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) = (59948890808642169052544920128853536792119232158972213085076747439684769672201685674373367348309590492953915316538539504911377807570654040888872169585438814397 : Int) * 326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 * 1321245944438 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogUp - q11EdgeS004G034082F02LogDown) / q11EdgeS004G034082F02LogDown)) = N3.frac (59948890808642169052544920128853536792119232158972213085076747439684769672201685674373367348309590492953915316538539504911377807570654040888872169585438814397) (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((59948890808642169052544920128853536792119232158972213085076747439684769672201685674373367348309590492953915316538539504911377807570654040888872169585438814397 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560) * (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 : Int) = (92002322774579510023927495833361789056471992424459284508995250408430588978255778351705111199350251143552125055400650198997967303871343753837404851544003373410538521576346157 : Int) * 326325133616368374434273370214282140075264035401884712855407823848565141004606783120068612740744160465326855876064815566883186835364926008134363055571662274560 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogUp - q11EdgeS004G034082F02LogDown) / q11EdgeS004G034082F02LogDown)) + ((q11EdgeS004G034082F02LogK : Rat) * L2.hi)) = N3.frac (92002322774579510023927495833361789056471992424459284508995250408430588978255778351705111199350251143552125055400650198997967303871343753837404851544003373410538521576346157) (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3250483811193 : Int) * 31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 ≤ (92002322774551945103509596414040265184514805198147719298786780323245887661705773316580284618054709076987880621953341549151594051675311667256873384216837778626513572290620883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20417390519523856655377434431813643348759101969774172783290320366824238711022387490167170123724785343217509900494266669947939237012311125742853098648471421017216005028446208 rfl
  have hInt114 : (92002322774551945103509596414040265184514805198147719298786780323245887661705773316580284618054709076987880621953341549151594051675311667256873384216837778626513572290620883 : Int) * 1099511627776 < ((3250483811193 : Int)+1) * 31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703399353252973487051285109190741652925471718912647519234992423909588975726764037244158453387809305651704717813306225758541441104003381563661932743784578982783994971553791 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogK : Rat) * L2.lo))) = N3.frac (3250483811193) 1099511627776 := root129_rdn_cert (3250483811193 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3250483811195 : Int)-1) * 31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 < (92002322774579510023927495833361789056471992424459284508995250408430588978255778351705111199350251143552125055400650198997967303871343753837404851544003373410538521576346157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19604551164947515217802612859298384531298089091773908144797333748356695695367365712730494086947531393545528001057360626367664723381915970517941132542702571160860541512056831 rfl
  have hInt118 : (92002322774579510023927495833361789056471992424459284508995250408430588978255778351705111199350251143552125055400650198997967303871343753837404851544003373410538521576346157 : Int) * 1099511627776 ≤ (3250483811195 : Int) * 31120789872776830142428719541004385001684573688686820302525312790733827686749151527411328577112594648869214618307572895706480678116314507306515031392256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11516238707829314924626106681706000470386484596912912157727979042377131991381785814680834490165063255323686617250212269338815954734398536788573898849553428839139458487943168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogUp - q11EdgeS004G034082F02LogDown) / q11EdgeS004G034082F02LogDown)) + ((q11EdgeS004G034082F02LogK : Rat) * L2.hi))) = N3.frac (3250483811195) 1099511627776 := root129_rup_cert (3250483811195 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082F02LogPositive.lo = N3.frac (3250483811193) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G034082F02LogPositive.hi = N3.frac (3250483811195) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3250483811193 : Int) * 1099511627776 = (3250483811193 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogK : Rat) * L2.lo))) = q11EdgeS004G034082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3250483811195 : Int) * 1099511627776 = (3250483811195 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082F02LogY * q11EdgeS004G034082F02LogP6) / ((1 : Rat) - (q11EdgeS004G034082F02LogY ^ 2))))) + ((q11EdgeS004G034082F02LogUp - q11EdgeS004G034082F02LogDown) / q11EdgeS004G034082F02LogDown)) + ((q11EdgeS004G034082F02LogK : Rat) * L2.hi))) = q11EdgeS004G034082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082F02LogValue : QI := ⟨((3250483811193 : Rat) / 1099511627776), ((3250483811195 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082F02LogValue_exact : logI q11EdgeS004G034082F02LogArgument = q11EdgeS004G034082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082F02LogArgument q11EdgeS004G034082F02LogK q11EdgeS004G034082F02LogPositive q11EdgeS004G034082F02LogValue q11EdgeS004G034082F02LogK_exact q11EdgeS004G034082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F02LogArgument = N3.frac (1360801460602498939217549502894105371858521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (1360801460602498939217549502894105371858521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1360801460602498939217549502894105371858520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F02LogPositive.lo = N3.frac (3250483811193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082F02LogPositive.hi = N3.frac (3250483811195) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G034082F02LogValue.lo = N3.frac (3250483811193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082F02LogValue.hi = N3.frac (3250483811195) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3250483811193 : Int) * 1099511627776 = (3250483811193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082F02LogPositive.lo = q11EdgeS004G034082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3250483811195 : Int) * 1099511627776 = (3250483811195 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G034082F02LogPositive.hi = q11EdgeS004G034082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082F02AtanMagnitude : Rat := ((1136458679681702362789 : Rat) / 263178893490000000000)
def q11EdgeS004G034082F02AtanReduced : Rat := ((263178893490000000000 : Rat) / 1136458679681702362789)
def q11EdgeS004G034082F02AtanRatio : Rat := ((-83743105721702362789 : Rat) / 4809013612216809451156)
def q11EdgeS004G034082F02AtanDown : Rat := ((-19146653745 : Rat) / 1099511627776)
def q11EdgeS004G034082F02AtanUp : Rat := ((-1196665859 : Rat) / 68719476736)
def q11EdgeS004G034082F02AtanIndex : Nat := 1
theorem q11EdgeS004G034082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082F02AtanArgument = q11EdgeS004G034082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082F02AtanArgument = N3.frac (1136458679681702362789) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (0 : Int) * 263178893490000000000 ≤ (1136458679681702362789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136458679681702362789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082F02AtanMagnitude = N3.frac (1136458679681702362789) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1136458679681702362789 : Int) * 263178893490000000000 = (1136458679681702362789 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082F02AtanArgument = q11EdgeS004G034082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082F02AtanMagnitude = q11EdgeS004G034082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G034082F02AtanMagnitude = N3.frac (1136458679681702362789) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (1 : Int) * 263178893490000000000 < (1136458679681702362789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873279786191702362788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263178893490000000000 * (1136458679681702362789 : Int) = (263178893490000000000 : Int) * 1 * (1136458679681702362789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082F02AtanMagnitude) = N3.frac (263178893490000000000) (1136458679681702362789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082F02AtanReduced = N3.frac (263178893490000000000) (1136458679681702362789) := rfl
  have hInt14 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263178893490000000000 : Int) * 1136458679681702362789 = (263178893490000000000 : Int) * 1136458679681702362789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082F02AtanMagnitude) = q11EdgeS004G034082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082F02AtanIndex_exact : atIdx q11EdgeS004G034082F02AtanReduced = q11EdgeS004G034082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G034082F02AtanReduced = N3.frac (263178893490000000000) (1136458679681702362789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1136458679681702362789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136458679681702362788 rfl
  have hInt12 : (1 : Int) * 1136458679681702362789 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 968972468238297637211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1136458679681702362789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136458679681702362788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263178893490000000000 : Int) * 8 < (3 : Int) * 1136458679681702362789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1303944891125107088366 rfl
  have hBridge25 : q11EdgeS004G034082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G034082F02AtanIndex]
theorem q11EdgeS004G034082F02AtanRatio_exact : (q11EdgeS004G034082F02AtanReduced - (q11EdgeS004G034082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082F02AtanReduced * ((q11EdgeS004G034082F02AtanIndex : Rat) / 4)) = q11EdgeS004G034082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G034082F02AtanReduced = N3.frac (263178893490000000000) (1136458679681702362789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G034082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G034082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4545834718726809451156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263178893490000000000 : Int) * 4 - (1 : Int) * 1136458679681702362789) * (4545834718726809451156 : Int) = (-83743105721702362789 : Int) * 1136458679681702362789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082F02AtanReduced - ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-83743105721702362789) (4545834718726809451156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263178893490000000000 : Int) * (1 : Int) * (1136458679681702362789 : Int) = (65794723372500000000 : Int) * 1136458679681702362789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082F02AtanReduced * ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (65794723372500000000) (1136458679681702362789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1136458679681702362789 + (65794723372500000000 : Int) * 1) * (1136458679681702362789 : Int) = (1202253403054202362789 : Int) * 1 * 1136458679681702362789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082F02AtanReduced * ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1202253403054202362789) (1136458679681702362789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4545834718726809451156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1136458679681702362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4809013612216809451156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1202253403054202362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-83743105721702362789 : Int) * 1136458679681702362789 * (4809013612216809451156 : Int) = (-83743105721702362789 : Int) * 4545834718726809451156 * (1202253403054202362789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082F02AtanReduced - ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F02AtanReduced * ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-83743105721702362789) (4809013612216809451156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082F02AtanRatio = N3.frac (-83743105721702362789) (4809013612216809451156) := rfl
  have hInt35 : (4809013612216809451156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4809013612216809451156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-83743105721702362789 : Int) * 4809013612216809451156 = (-83743105721702362789 : Int) * 4809013612216809451156 := rfl
  have hBridge38 : ((q11EdgeS004G034082F02AtanReduced - ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F02AtanReduced * ((q11EdgeS004G034082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082F02AtanDown_exact : rdn q11EdgeS004G034082F02AtanRatio = q11EdgeS004G034082F02AtanDown := by
  have hBridge1 : q11EdgeS004G034082F02AtanRatio = N3.frac (-83743105721702362789) (4809013612216809451156) := rfl
  have hInt2 : 0 < (4809013612216809451156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-19146653745 : Int) * 4809013612216809451156 ≤ (-83743105721702362789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1020328270008740751956 rfl
  have hInt4 : (-83743105721702362789 : Int) * 1099511627776 < ((-19146653745 : Int)+1) * 4809013612216809451156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3788685342208068699199 rfl
  have hBridge5 : (rdn q11EdgeS004G034082F02AtanRatio) = N3.frac (-19146653745) 1099511627776 := root129_rdn_cert (-19146653745 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19146653745 : Int) * 1099511627776 = (-19146653745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082F02AtanRatio) = q11EdgeS004G034082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082F02AtanUp_exact : rup q11EdgeS004G034082F02AtanRatio = q11EdgeS004G034082F02AtanUp := by
  have hBridge1 : q11EdgeS004G034082F02AtanRatio = N3.frac (-83743105721702362789) (4809013612216809451156) := rfl
  have hInt2 : 0 < (4809013612216809451156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-19146653744 : Int)-1) * 4809013612216809451156 < (-83743105721702362789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020328270008740751955 rfl
  have hInt4 : (-83743105721702362789 : Int) * 1099511627776 ≤ (-19146653744 : Int) * 4809013612216809451156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3788685342208068699200 rfl
  have hBridge5 : (rup q11EdgeS004G034082F02AtanRatio) = N3.frac (-19146653744) 1099511627776 := root129_rup_cert (-19146653744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F02AtanUp = N3.frac (-1196665859) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19146653744 : Int) * 68719476736 = (-1196665859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082F02AtanRatio) = q11EdgeS004G034082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082F02AtanH0 : Rat := ((198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G034082F02AtanH1 : Rat := ((164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G034082F02AtanH2 : Rat := ((136017763132962692285952758177437003114664042062945180962818239662994858877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G034082F02AtanH3 : Rat := ((16072727254286106654954330158057833022036692483911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G034082F02AtanH4 : Rat := ((13294884666614242619042711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G034082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F02AtanP1 : Rat := ((366594349630922525025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G034082F02AtanP2 : Rat := ((134391417181319066060015400033921751250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G034082F02AtanP3 : Rat := ((49267134177563650253285333924169816696450189670439276609390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G034082F02AtanP4 : Rat := ((18061053012003341466720757021637412998522000520176968773664204457909278751562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G034082F02AtanP5 : Rat := ((6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G034082F02AtanP6 : Rat := ((2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G034082F02AtanH6_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 6 0 = q11EdgeS004G034082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082F02AtanH5_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 5 1 = q11EdgeS004G034082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-366594349630922525025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH6)) = q11EdgeS004G034082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F02AtanDown ^ 2) 5 0 q11EdgeS004G034082F02AtanH6 q11EdgeS004G034082F02AtanH5 q11EdgeS004G034082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17577c4de68c5ac4 : q11EdgeS004G034082F02AtanH4 = N3.frac (13294884666614242619042711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanH4_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 4 2 = q11EdgeS004G034082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH4 = N3.frac (13294884666614242619042711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17577c4de68c5ac4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-366594349630922525025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-366594349630922525025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH5) = N3.frac (-366594349630922525025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-366594349630922525025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294884666614242619042711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH5)) = N3.frac (13294884666614242619042711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294884666614242619042711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294884666614242619042711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH5)) = q11EdgeS004G034082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F02AtanDown ^ 2) 4 1 q11EdgeS004G034082F02AtanH5 q11EdgeS004G034082F02AtanH4 q11EdgeS004G034082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c2c9b7c81117a89 : q11EdgeS004G034082F02AtanH3 = N3.frac (16072727254286106654954330158057833022036692483911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanH3_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 3 3 = q11EdgeS004G034082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH3 = N3.frac (16072727254286106654954330158057833022036692483911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c2c9b7c81117a89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F02AtanH4 = N3.frac (13294884666614242619042711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17577c4de68c5ac4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-366594349630922525025 : Int) * (13294884666614242619042711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-541536621975063612314714545897170596937926975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH4) = N3.frac (-541536621975063612314714545897170596937926975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-541536621975063612314714545897170596937926975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072727254286106654954330158057833022036692483911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH4)) = N3.frac (16072727254286106654954330158057833022036692483911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072727254286106654954330158057833022036692483911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072727254286106654954330158057833022036692483911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH4)) = q11EdgeS004G034082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F02AtanDown ^ 2) 3 2 q11EdgeS004G034082F02AtanH4 q11EdgeS004G034082F02AtanH3 q11EdgeS004G034082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60f32e2f4d582ec7 : q11EdgeS004G034082F02AtanH2 = N3.frac (136017763132962692285952758177437003114664042062945180962818239662994858877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanH2_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 2 4 = q11EdgeS004G034082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH2 = N3.frac (136017763132962692285952758177437003114664042062945180962818239662994858877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60f32e2f4d582ec7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F02AtanH3 = N3.frac (16072727254286106654954330158057833022036692483911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c2c9b7c81117a89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-366594349630922525025 : Int) * (16072727254286106654954330158057833022036692483911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-5892170994580218392229875953544520810443599295495762509087567307372775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH3) = N3.frac (-5892170994580218392229875953544520810443599295495762509087567307372775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-5892170994580218392229875953544520810443599295495762509087567307372775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136017763132962692285952758177437003114664042062945180962818239662994858877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH3)) = N3.frac (136017763132962692285952758177437003114664042062945180962818239662994858877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136017763132962692285952758177437003114664042062945180962818239662994858877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136017763132962692285952758177437003114664042062945180962818239662994858877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH3)) = q11EdgeS004G034082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F02AtanDown ^ 2) 2 3 q11EdgeS004G034082F02AtanH3 q11EdgeS004G034082F02AtanH2 q11EdgeS004G034082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4131e6551495d8d1 : q11EdgeS004G034082F02AtanH1 = N3.frac (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanH1_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 1 5 = q11EdgeS004G034082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH1 = N3.frac (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4131e6551495d8d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F02AtanH2 = N3.frac (136017763132962692285952758177437003114664042062945180962818239662994858877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60f32e2f4d582ec7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-366594349630922525025 : Int) * (136017763132962692285952758177437003114664042062945180962818239662994858877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-9972668682796265836791469970997469634500601568349326532135545867159684817732601497854075179385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH2) = N3.frac (-9972668682796265836791469970997469634500601568349326532135545867159684817732601497854075179385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-9972668682796265836791469970997469634500601568349326532135545867159684817732601497854075179385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH2)) = N3.frac (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH2)) = q11EdgeS004G034082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F02AtanDown ^ 2) 1 4 q11EdgeS004G034082F02AtanH2 q11EdgeS004G034082F02AtanH1 q11EdgeS004G034082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75a8357504b3430b : q11EdgeS004G034082F02AtanH0 = N3.frac (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanH0_exact : hsum (-q11EdgeS004G034082F02AtanDown ^ 2) 0 6 = q11EdgeS004G034082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge8 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (-366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F02AtanH0 = N3.frac (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75a8357504b3430b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F02AtanH1 = N3.frac (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4131e6551495d8d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-366594349630922525025 : Int) * (164441083759861687546906296965142520415504746416757215306325797164709439830656124547274518468578197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-20094390717850183819972992517262938990753795136201353601802708148985784557109505939893964108041408419615035057633959975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH1) = N3.frac (-20094390717850183819972992517262938990753795136201353601802708148985784557109505939893964108041408419615035057633959975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-20094390717850183819972992517262938990753795136201353601802708148985784557109505939893964108041408419615035057633959975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH1)) = N3.frac (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F02AtanDown ^ 2)) * q11EdgeS004G034082F02AtanH1)) = q11EdgeS004G034082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F02AtanDown ^ 2) 0 5 q11EdgeS004G034082F02AtanH1 q11EdgeS004G034082F02AtanH0 q11EdgeS004G034082F02AtanH1_exact hBridge33
theorem q11EdgeS004G034082F02AtanP0_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20fb7a0c679cdeed : q11EdgeS004G034082F02AtanP1 = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanP1_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP1 = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20fb7a0c679cdeed
  have hBridge2 : q11EdgeS004G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge10 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (366594349630922525025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02AtanP0 * (q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366594349630922525025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (366594349630922525025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F02AtanP0 * (q11EdgeS004G034082F02AtanDown ^ 2)) = q11EdgeS004G034082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02AtanDown ^ 2) 0 q11EdgeS004G034082F02AtanP0 q11EdgeS004G034082F02AtanP1 q11EdgeS004G034082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84bbcf08e049e576 : q11EdgeS004G034082F02AtanP2 = N3.frac (134391417181319066060015400033921751250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanP2_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP2 = N3.frac (134391417181319066060015400033921751250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84bbcf08e049e576
  have hBridge2 : q11EdgeS004G034082F02AtanP1 = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20fb7a0c679cdeed
  have hBridge3 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge10 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366594349630922525025 : Int) * (366594349630922525025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (134391417181319066060015400033921751250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02AtanP1 * (q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (134391417181319066060015400033921751250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134391417181319066060015400033921751250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (134391417181319066060015400033921751250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F02AtanP1 * (q11EdgeS004G034082F02AtanDown ^ 2)) = q11EdgeS004G034082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02AtanDown ^ 2) 1 q11EdgeS004G034082F02AtanP1 q11EdgeS004G034082F02AtanP2 q11EdgeS004G034082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bfef98b6e8663fcb : q11EdgeS004G034082F02AtanP3 = N3.frac (49267134177563650253285333924169816696450189670439276609390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanP3_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP3 = N3.frac (49267134177563650253285333924169816696450189670439276609390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bfef98b6e8663fcb
  have hBridge2 : q11EdgeS004G034082F02AtanP2 = N3.frac (134391417181319066060015400033921751250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84bbcf08e049e576
  have hBridge3 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge10 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134391417181319066060015400033921751250625 : Int) * (366594349630922525025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (49267134177563650253285333924169816696450189670439276609390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02AtanP2 * (q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (49267134177563650253285333924169816696450189670439276609390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49267134177563650253285333924169816696450189670439276609390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (49267134177563650253285333924169816696450189670439276609390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F02AtanP2 * (q11EdgeS004G034082F02AtanDown ^ 2)) = q11EdgeS004G034082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02AtanDown ^ 2) 2 q11EdgeS004G034082F02AtanP2 q11EdgeS004G034082F02AtanP3 q11EdgeS004G034082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f100822c95a9a4c1 : q11EdgeS004G034082F02AtanP4 = N3.frac (18061053012003341466720757021637412998522000520176968773664204457909278751562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanP4_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP4 = N3.frac (18061053012003341466720757021637412998522000520176968773664204457909278751562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f100822c95a9a4c1
  have hBridge2 : q11EdgeS004G034082F02AtanP3 = N3.frac (49267134177563650253285333924169816696450189670439276609390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bfef98b6e8663fcb
  have hBridge3 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge10 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49267134177563650253285333924169816696450189670439276609390625 : Int) * (366594349630922525025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18061053012003341466720757021637412998522000520176968773664204457909278751562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02AtanP3 * (q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (18061053012003341466720757021637412998522000520176968773664204457909278751562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18061053012003341466720757021637412998522000520176968773664204457909278751562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18061053012003341466720757021637412998522000520176968773664204457909278751562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F02AtanP3 * (q11EdgeS004G034082F02AtanDown ^ 2)) = q11EdgeS004G034082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02AtanDown ^ 2) 3 q11EdgeS004G034082F02AtanP3 q11EdgeS004G034082F02AtanP4 q11EdgeS004G034082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c201ea49006eced2 : q11EdgeS004G034082F02AtanP5 = N3.frac (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanP5_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP5 = N3.frac (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c201ea49006eced2
  have hBridge2 : q11EdgeS004G034082F02AtanP4 = N3.frac (18061053012003341466720757021637412998522000520176968773664204457909278751562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f100822c95a9a4c1
  have hBridge3 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge10 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18061053012003341466720757021637412998522000520176968773664204457909278751562890625 : Int) * (366594349630922525025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02AtanP4 * (q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F02AtanP4 * (q11EdgeS004G034082F02AtanDown ^ 2)) = q11EdgeS004G034082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02AtanDown ^ 2) 4 q11EdgeS004G034082F02AtanP4 q11EdgeS004G034082F02AtanP5 q11EdgeS004G034082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e732b74de51086a5 : q11EdgeS004G034082F02AtanP6 = N3.frac (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanP6_exact : (q11EdgeS004G034082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G034082F02AtanP6 = N3.frac (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e732b74de51086a5
  have hBridge2 : q11EdgeS004G034082F02AtanP5 = N3.frac (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c201ea49006eced2
  have hBridge3 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19146653745 : Int) * (-19146653745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366594349630922525025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F02AtanDown ^ 2) = (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanDown) := pow_two q11EdgeS004G034082F02AtanDown
  have hBridge10 : (q11EdgeS004G034082F02AtanDown ^ 2) = N3.frac (366594349630922525025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6621079982584979321760730917055093358908285911908194393579173976380947543030714103542716743212900390625 : Int) * (366594349630922525025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F02AtanP5 * (q11EdgeS004G034082F02AtanDown ^ 2)) = N3.frac (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F02AtanP5 * (q11EdgeS004G034082F02AtanDown ^ 2)) = q11EdgeS004G034082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F02AtanDown ^ 2) 5 q11EdgeS004G034082F02AtanP5 q11EdgeS004G034082F02AtanP6 q11EdgeS004G034082F02AtanP5_exact hBridge19
def q11EdgeS004G034082F02AtanSeries : QI := ⟨((-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245 : Rat) / (1001 * 2 ^ 520)), ((-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G034082F02AtanShifted : QI := ⟨((372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711 : Rat) / (477313995361328125 * 2 ^ 520)), ((372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G034082F02AtanPositive : QI := ⟨((2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G034082F02AtanValue : QI := ⟨((1476896656267 : Rat) / 1099511627776), ((1476896656269 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6de8e8ed711f7d48 : q11EdgeS004G034082F02AtanSeries.lo = N3.frac (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92551e3c5aa83fb0 : q11EdgeS004G034082F02AtanSeries.hi = N3.frac (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanSeries_exact : atser q11EdgeS004G034082F02AtanRatio = q11EdgeS004G034082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082F02AtanRatio q11EdgeS004G034082F02AtanDown q11EdgeS004G034082F02AtanUp q11EdgeS004G034082F02AtanH0 q11EdgeS004G034082F02AtanP6 q11EdgeS004G034082F02AtanSeries
    q11EdgeS004G034082F02AtanDown_exact q11EdgeS004G034082F02AtanUp_exact q11EdgeS004G034082F02AtanH0_exact q11EdgeS004G034082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F02AtanDown = N3.frac (-19146653745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082F02AtanUp = N3.frac (-1196665859) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G034082F02AtanH0 = N3.frac (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75a8357504b3430b
  have hBridge7 : q11EdgeS004G034082F02AtanP6 = N3.frac (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e732b74de51086a5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19146653745 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19146653744 rfl
  have hBridge11 : q11EdgeS004G034082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-19146653745 : Int) * (198813146221974111219685803251714651384396592252714009134358967745480881110739662480542798238462571612144929206843923029977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-3806606470666193217877443702552775507600426447620664669406338337958345719144843318353120757525238799800005396280978078512400874313865 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanH0) = N3.frac (-3806606470666193217877443702552775507600426447620664669406338337958345719144843318353120757525238799800005396280978078512400874313865) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082F02AtanDown) = N3.frac (19146653745) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19146653745) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19146653745 : Int) * (2427250510070060332644334864624677226121189763621380196415359786614635932972531258944368821505583532679245223731933837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) = N3.frac (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) / (13 : Rat)) = N3.frac (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-3806606470666193217877443702552775507600426447620664669406338337958345719144843318353120757525238799800005396280978078512400874313865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanH0) - (((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) / (13 : Rat))) = N3.frac (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-3806606470666193217877443702552775507600426447620664669406338337958345719144843318353120757525238799800005396280978078512400874313865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46473725068686080880400599888800144230929489811496963899764984033907519957860084611196764042941117484383400446740393893340758056640625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-59824763017506220565405736507073399881480395851607771810370769872501836112895222396533353441786686100446546880532538559670914257856170954219631961350351764995 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanH0) + (((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) / (13 : Rat))) = N3.frac (-59824763017506220565405736507073399881480395851607771810370769872501836112895222396533353441786686100446546880532538559670914257856170954219631961350351764995) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1196665859 : Int) * 1099511627776 - (-19146653745 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G034082F02AtanUp - q11EdgeS004G034082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-59824763017506220565405736507073399881480395851607771810370769872501836112895222396533353441786686100446546880532538559670914257856170954219631961350351764995 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanH0) + (((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F02AtanUp - q11EdgeS004G034082F02AtanDown)) = N3.frac (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082F02AtanSeries.lo = N3.frac (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6de8e8ed711f7d48
  have hBridge53 : q11EdgeS004G034082F02AtanSeries.hi = N3.frac (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92551e3c5aa83fb0
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanH0) - (((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) / (13 : Rat))) = q11EdgeS004G034082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082F02AtanDown * q11EdgeS004G034082F02AtanH0) + (((-q11EdgeS004G034082F02AtanDown) * q11EdgeS004G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F02AtanUp - q11EdgeS004G034082F02AtanDown)) = q11EdgeS004G034082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c9d58cccbd9389c8 : q11EdgeS004G034082F02AtanShifted.lo = N3.frac (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b21216bc7bf90e4 : q11EdgeS004G034082F02AtanShifted.hi = N3.frac (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanShifted_exact : atanS q11EdgeS004G034082F02AtanReduced = q11EdgeS004G034082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082F02AtanReduced q11EdgeS004G034082F02AtanRatio q11EdgeS004G034082F02AtanIndex q11EdgeS004G034082F02AtanSeries q11EdgeS004G034082F02AtanShifted
    q11EdgeS004G034082F02AtanIndex_exact q11EdgeS004G034082F02AtanRatio_exact q11EdgeS004G034082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082F02AtanSeries.lo = N3.frac (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6de8e8ed711f7d48
  have hBridge9 : q11EdgeS004G034082F02AtanSeries.hi = N3.frac (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92551e3c5aa83fb0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-59824763017506220565412893460733977537935977543990647032582333013932806645335786204074575199860196553476671182195151491763509301524968974879206438091074421245 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G034082F02AtanSeries.lo) = N3.frac (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-59824763014381350266539428283460421054457436379553425069563133750491819996310225285974768056046259691279991417401551801618386228337827530564664387758755298819 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G034082F02AtanSeries.hi) = N3.frac (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082F02AtanShifted.lo = N3.frac (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9d58cccbd9389c8
  have hBridge21 : q11EdgeS004G034082F02AtanShifted.hi = N3.frac (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b21216bc7bf90e4
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G034082F02AtanSeries.lo) = q11EdgeS004G034082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G034082F02AtanSeries.hi) = q11EdgeS004G034082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_96dabd5e40df4880 : q11EdgeS004G034082F02AtanPositive.lo = N3.frac (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f86b9545f5441a4d : q11EdgeS004G034082F02AtanPositive.hi = N3.frac (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F02AtanPositive_exact : atanP q11EdgeS004G034082F02AtanMagnitude = q11EdgeS004G034082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082F02AtanMagnitude q11EdgeS004G034082F02AtanReduced q11EdgeS004G034082F02AtanShifted q11EdgeS004G034082F02AtanPositive
    q11EdgeS004G034082F02AtanReduced_exact q11EdgeS004G034082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F02AtanMagnitude = N3.frac (1136458679681702362789) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (1 : Int) * 263178893490000000000 < (1136458679681702362789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873279786191702362788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082F02AtanShifted.lo = N3.frac (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9d58cccbd9389c8
  have hBridge24 : q11EdgeS004G034082F02AtanShifted.hi = N3.frac (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b21216bc7bf90e4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (372829712948769198290872954249280031783197816601437529291416338358788064744780273195567552878633819457562650619070309599721573320536729693041945092898487888265844332467330337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F02AtanShifted.hi) = N3.frac (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (372829712947279144014528117234574232295046541031370268275759912883245788665683756185477423088139381967875988915438090428351354718885531409269619023867709249959042249299583711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F02AtanShifted.lo) = N3.frac (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082F02AtanPositive.lo = N3.frac (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96dabd5e40df4880
  have hBridge46 : q11EdgeS004G034082F02AtanPositive.hi = N3.frac (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f86b9545f5441a4d
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F02AtanShifted.hi) = q11EdgeS004G034082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F02AtanShifted.lo) = q11EdgeS004G034082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082F02AtanValue_exact : atanI q11EdgeS004G034082F02AtanArgument = q11EdgeS004G034082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082F02AtanArgument q11EdgeS004G034082F02AtanMagnitude q11EdgeS004G034082F02AtanPositive q11EdgeS004G034082F02AtanValue
    q11EdgeS004G034082F02AtanMagnitude_exact q11EdgeS004G034082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F02AtanArgument = N3.frac (1136458679681702362789) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (0 : Int) * 263178893490000000000 ≤ (1136458679681702362789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136458679681702362789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F02AtanPositive.lo = N3.frac (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96dabd5e40df4880
  have hBridge10 : q11EdgeS004G034082F02AtanPositive.hi = N3.frac (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f86b9545f5441a4d
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1476896656267 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1255312966301763491245379520777805281050983367800722237125725041923194498489131973337349107074026189269099086529007442601675035831821127266608522128975236630328577462766665728 rfl
  have hInt13 : (2200656173546841571706123559957986463431183607168776532696115031271502730164631021538721996865798108485401441158468923112526117286100169796636251793614283683232480082215559903 : Int) * 1099511627776 < ((1476896656267 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 383019032950255514696221922484408094633445976243831690010662287808920466611407641381727574135088841384919698876836372938438201069394511956582405929507451369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G034082F02AtanPositive.lo) = N3.frac (1476896656267) 1099511627776 := root129_rdn_cert (1476896656267 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1476896656269 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1255312978915071379511847280866966624729286206343565336596897659690190534933762417540239958402491234151172389889768241180334177338716238628387945297328302979257458715938258943 rfl
  have hInt17 : (2200656173548331625990660056968952357949042889955154860590193603467267775879409475197472701481795244048683486268146717437166429814780587158109144047151140517655236805675719969 : Int) * 1099511627776 ≤ (1476896656269 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 383019020336947626429754162395246750955143137700988590539489670041924430166777197178836722806623796502846395516075574359779059562499400594802982761154385020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G034082F02AtanPositive.hi) = N3.frac (1476896656269) 1099511627776 := root129_rup_cert (1476896656269 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082F02AtanValue.lo = N3.frac (1476896656267) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082F02AtanValue.hi = N3.frac (1476896656269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1476896656267 : Int) * 1099511627776 = (1476896656267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082F02AtanPositive.lo) = q11EdgeS004G034082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1476896656269 : Int) * 1099511627776 = (1476896656269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082F02AtanPositive.hi) = q11EdgeS004G034082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082F02 : EV := ⟨⟨((1853409444795 : Rat) / 549755813888), ((3706818889597 : Rat) / 1099511627776)⟩, ⟨((3250483811193 : Rat) / 2199023255552), ((3250483811195 : Rat) / 2199023255552)⟩, ⟨((1476896656267 : Rat) / 1099511627776), ((1476896656269 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082F02AtU_exact : edge q11EdgeS004G034082F02U q11EdgeS004G034082Y = q11EdgeS004G034082F02 := by
  refine q11Edge082_exact q11EdgeS004G034082F02U q11EdgeS004G034082Y q11EdgeS004G034082F02LogArgument q11EdgeS004G034082F02AtanArgument q11EdgeS004G034082F02LogValue q11EdgeS004G034082F02AtanValue q11EdgeS004G034082F02
    q11EdgeS004G034082F02LogArgument_exact q11EdgeS004G034082F02AtanArgument_exact q11EdgeS004G034082F02LogValue_exact q11EdgeS004G034082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F02U = N3.frac (1136458679681702362789) (266039101064644805000) := rfl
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
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (1136458679681702362789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136458679681702362789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082F02LogValue.lo = N3.frac (3250483811193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082F02LogValue.hi = N3.frac (3250483811195) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3250483811193 : Int) * (2199023255552 : Int) = (3250483811193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) = N3.frac (3250483811193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3250483811195 : Int) * (2199023255552 : Int) = (3250483811195 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) = N3.frac (3250483811195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082F02AtanValue.lo = N3.frac (1476896656267) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082F02AtanValue.hi = N3.frac (1476896656269) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3250483811193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1051460555641 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) - (1 : Rat)) = N3.frac (1051460555641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1136458679681702362789 : Int) * (1051460555641 : Int) * (585026170127302768297624207360000 : Int) = (1194941474801160003398904502442749 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) - (1 : Rat))) = N3.frac (1194941474801160003398904502442749) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (1476896656267 : Int) * (457051695411955287732518912 : Int) = (607325043430359271877859375 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.lo) = N3.frac (607325043430359271877859375) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1194941474801160003398904502442749 : Int) * 457051695411955287732518912 + (607325043430359271877859375 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (1972317530392019871402564502442749 : Int) * 585026170127302768297624207360000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.lo)) = N3.frac (1972317530392019871402564502442749) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3250483811195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1051460555643 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) - (1 : Rat)) = N3.frac (1051460555643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1136458679681702362789 : Int) * (1051460555643 : Int) * (585026170127302768297624207360000 : Int) = (1194941474803432920758267907168327 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) - (1 : Rat))) = N3.frac (1194941474803432920758267907168327) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (1476896656269 : Int) * (457051695411955287732518912 : Int) = (607325043431181705920015625 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.hi) = N3.frac (607325043431181705920015625) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1194941474803432920758267907168327 : Int) * 457051695411955287732518912 + (607325043431181705920015625 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (1972317530395345504335887907168327 : Int) * 585026170127302768297624207360000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.hi)) = N3.frac (1972317530395345504335887907168327) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3706818889590 : Int) * 585026170127302768297624207360000 ≤ (1972317530392019871402564502442749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91243683639469300363375855796224 rfl
  have hInt80 : (1972317530392019871402564502442749 : Int) * 1099511627776 < ((3706818889590 : Int)+1) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493782486487833467934248351563775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.lo))) = N3.frac (3706818889590) 1099511627776 := root129_rdn_cert (3706818889590 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3706818889597 : Int)-1) * 585026170127302768297624207360000 < (1972317530395345504335887907168327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237658742779543093836347974090751 rfl
  have hInt84 : (1972317530395345504335887907168327 : Int) * 1099511627776 ≤ (3706818889597 : Int) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347367427347759674461276233269248 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.hi))) = N3.frac (3706818889597) 1099511627776 := root129_rup_cert (3706818889597 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082F02.g.lo = N3.frac (1853409444795) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3706818889590 : Int) * 549755813888 = (1853409444795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.lo))) = q11EdgeS004G034082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082F02.g.hi = N3.frac (3706818889597) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3706818889597 : Int) * 1099511627776 = (3706818889597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F02AtanValue.hi))) = q11EdgeS004G034082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082F02.l.lo = N3.frac (3250483811193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3250483811193 : Int) * 2199023255552 = (3250483811193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.lo) = q11EdgeS004G034082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082F02.l.hi = N3.frac (3250483811195) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3250483811195 : Int) * 2199023255552 = (3250483811195 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F02LogValue.hi) = q11EdgeS004G034082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082F02.a.lo = N3.frac (1476896656267) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1476896656267 : Int) * 1099511627776 = (1476896656267 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082F02AtanValue.lo = q11EdgeS004G034082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082F02.a.hi = N3.frac (1476896656269) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1476896656269 : Int) * 1099511627776 = (1476896656269 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082F02AtanValue.hi = q11EdgeS004G034082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082F02_exact : edge (q11EdgeS004G034082X + frequencyEdge 2) q11EdgeS004G034082Y = q11EdgeS004G034082F02 := by
  rw [q11EdgeS004G034082F02U_exact]
  exact q11EdgeS004G034082F02AtU_exact

end Li2Lean.P0.Q11Data
end
