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
def q11EdgeS004G034082E2U : Rat := ((-60717275109199259711 : Rat) / 266039101064644805000)
def q11EdgeS004G034082E2LogArgument : Rat := ((72949717475306952355362893371430427803521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082E2AtanArgument : Rat := ((-60717275109199259711 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082E2U_exact : q11EdgeS004G034082X - 2 = q11EdgeS004G034082E2U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 1 - (2 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (-60717275109199259711 : Int) * 266039101064644805000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082X - (2 : Rat)) = N3.frac (-60717275109199259711) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082E2U = N3.frac (-60717275109199259711) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-60717275109199259711 : Int) * 266039101064644805000 = (-60717275109199259711 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X - (2 : Rat)) = q11EdgeS004G034082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082E2LogArgument_exact : q11EdgeS004G034082E2U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082E2LogArgument := by
  have hBridge1 : q11EdgeS004G034082E2U = N3.frac (-60717275109199259711) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60717275109199259711 : Int) * (-60717275109199259711 : Int) * (70776803295284292617219560813488025000000 : Int) = (3686587496686187975262893371430427803521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082E2U * q11EdgeS004G034082E2U) = N3.frac (3686587496686187975262893371430427803521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2U ^ 2) = (q11EdgeS004G034082E2U * q11EdgeS004G034082E2U) := pow_two q11EdgeS004G034082E2U
  have hBridge8 : (q11EdgeS004G034082E2U ^ 2) = N3.frac (3686587496686187975262893371430427803521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3686587496686187975262893371430427803521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (72949717475306952355362893371430427803521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082E2U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082E2LogArgument = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72949717475306952355362893371430427803521 : Int) * 70776803295284292617219560813488025000000 = (72949717475306952355362893371430427803521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082E2U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082E2AtanArgument_exact : q11EdgeS004G034082E2U / q11EdgeS004G034082Y = q11EdgeS004G034082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G034082E2U = N3.frac (-60717275109199259711) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60717275109199259711 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (-60717275109199259711 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082E2U / q11EdgeS004G034082Y) = N3.frac (-60717275109199259711) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082E2AtanArgument = N3.frac (-60717275109199259711) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-60717275109199259711 : Int) * 263178893490000000000 = (-60717275109199259711 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082E2U / q11EdgeS004G034082Y) = q11EdgeS004G034082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082E2LogK : Int := 0
def q11EdgeS004G034082E2LogDown : Rat := ((566633832503 : Rat) / 549755813888)
def q11EdgeS004G034082E2LogUp : Rat := ((1133267665007 : Rat) / 1099511627776)
def q11EdgeS004G034082E2LogY : Rat := ((16878018615 : Rat) / 1116389646391)
theorem q11EdgeS004G034082E2LogK_exact : logRed q11EdgeS004G034082E2LogArgument = q11EdgeS004G034082E2LogK := by
  have hBridge1 : q11EdgeS004G034082E2LogArgument = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22070285300750501974933262984190934661119 : Int) * 72949717475306952355362893371430427803521 + (22747863739650436000575353594498277444386 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082E2LogArgument.num = (72949717475306952355362893371430427803521 : Int) ∧ q11EdgeS004G034082E2LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-22070285300750501974933262984190934661119) (22747863739650436000575353594498277444386) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 72949717475306952355362893371430427803521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (72949717475306952355362893371430427803521 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 72949717475306952355362893371430427803521 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72949717475306952355362893371430427803521 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (72949717475306952355362893371430427803521 : Int) * 70776803295284292617219560813488025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082E2LogArgument / pow2z (0 : Int)) = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (72949717475306952355362893371430427803521 : Int) * 3 ≤ (4 : Int) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64258060755216313402789563139660816589437 rfl
  have hBridge42 : (q11EdgeS004G034082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt45 : (2 : Int) * 70776803295284292617219560813488025000000 ≤ (72949717475306952355362893371430427803521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77295545835352271831649558487315233410563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G034082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 72949717475306952355362893371430427803521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G034082E2LogDown_exact : rdn (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK) = q11EdgeS004G034082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G034082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G034082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogArgument = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72949717475306952355362893371430427803521 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (72949717475306952355362893371430427803521 : Int) * 70776803295284292617219560813488025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK) = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70776803295284292617219560813488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133267665006 : Int) * 70776803295284292617219560813488025000000 ≤ (72949717475306952355362893371430427803521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38263644229875862880198285692869864199296 rfl
  have hInt18 : (72949717475306952355362893371430427803521 : Int) * 1099511627776 < ((1133267665006 : Int)+1) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32513159065408429737021275120618160800703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK)) = N3.frac (1133267665006) 1099511627776 := root129_rdn_cert (1133267665006 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082E2LogDown = N3.frac (566633832503) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133267665006 : Int) * 549755813888 = (566633832503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK)) = q11EdgeS004G034082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082E2LogUp_exact : rup (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK) = q11EdgeS004G034082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G034082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G034082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogArgument = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72949717475306952355362893371430427803521 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (72949717475306952355362893371430427803521 : Int) * 70776803295284292617219560813488025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK) = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70776803295284292617219560813488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133267665007 : Int)-1) * 70776803295284292617219560813488025000000 < (72949717475306952355362893371430427803521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38263644229875862880198285692869864199295 rfl
  have hInt18 : (72949717475306952355362893371430427803521 : Int) * 1099511627776 ≤ (1133267665007 : Int) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32513159065408429737021275120618160800704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK)) = N3.frac (1133267665007) 1099511627776 := root129_rup_cert (1133267665007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082E2LogUp = N3.frac (1133267665007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133267665007 : Int) * 1099511627776 = (1133267665007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082E2LogArgument / pow2z q11EdgeS004G034082E2LogK)) = q11EdgeS004G034082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082E2LogY_exact : logCoordinate q11EdgeS004G034082E2LogDown = q11EdgeS004G034082E2LogY := by
  have hBridge1 : q11EdgeS004G034082E2LogDown = N3.frac (566633832503) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566633832503 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16878018615 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082E2LogDown - (1 : Rat)) = N3.frac (16878018615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566633832503 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116389646391 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082E2LogDown + (1 : Rat)) = N3.frac (1116389646391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16878018615 : Int) * 549755813888 * (1116389646391 : Int) = (16878018615 : Int) * 549755813888 * (1116389646391 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082E2LogDown - (1 : Rat)) / (q11EdgeS004G034082E2LogDown + (1 : Rat))) = N3.frac (16878018615) (1116389646391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082E2LogDown = ((q11EdgeS004G034082E2LogDown - (1 : Rat)) / (q11EdgeS004G034082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082E2LogDown = N3.frac (16878018615) (1116389646391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt23 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16878018615 : Int) * 1116389646391 = (16878018615 : Int) * 1116389646391 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082E2LogDown = q11EdgeS004G034082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082E2LogH0 : Rat := ((231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652 : Rat) / 231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877)
def q11EdgeS004G034082E2LogH1 : Rat := ((185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837 : Rat) / 557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751)
def q11EdgeS004G034082E2LogH2 : Rat := ((149092719370895252351003775903558957812920294101867660896422534778721537632 : Rat) / 745341889721795835011614588748837500430716442131728955634727386835056588785)
def q11EdgeS004G034082E2LogH3 : Rat := ((17089647277584897229756894393418688109509458930071 : Rat) / 119606264150864464745081404419415031958556976140397)
def q11EdgeS004G034082E2LogH4 : Rat := ((13712148075870556791237716 : Rat) / 123386258414333179913163219)
def q11EdgeS004G034082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082E2LogP1 : Rat := ((284867512368286518225 : Rat) / 1246325842569022019324881)
def q11EdgeS004G034082E2LogP2 : Rat := ((81149499602895872435431771906293257150625 : Rat) / 1553328105855382659027031226226169246215025664161)
def q11EdgeS004G034082E2LogP3 : Rat := ((23116856081808201840202370495166175706785867636798265632640625 : Rat) / 1935952960316352818211985944802175325794068680861633650999291913857289841)
def q11EdgeS004G034082E2LogP4 : Rat := ((6585241285800397358089829277436365359203151674296787274277582970438892693937890625 : Rat) / 2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921)
def q11EdgeS004G034082E2LogP5 : Rat := ((1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625 : Rat) / 3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401)
def q11EdgeS004G034082E2LogP6 : Rat := ((534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625 : Rat) / 3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281)
theorem q11EdgeS004G034082E2LogH6_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 6 0 = q11EdgeS004G034082E2LogH6 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082E2LogH5_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 5 1 = q11EdgeS004G034082E2LogH5 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284867512368286518225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246325842569022019324881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH6)) = q11EdgeS004G034082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 5 0 q11EdgeS004G034082E2LogH6 q11EdgeS004G034082E2LogH5 q11EdgeS004G034082E2LogH6_exact hBridge32
theorem q11EdgeS004G034082E2LogH4_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 4 2 = q11EdgeS004G034082E2LogH4 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH4 = N3.frac (13712148075870556791237716) (123386258414333179913163219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13709584268259242212573691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284867512368286518225 : Int) * (1 : Int) * (13709584268259242212573691 : Int) = (284867512368286518225 : Int) * 1246325842569022019324881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH5) = N3.frac (284867512368286518225) (13709584268259242212573691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13709584268259242212573691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123386258414333179913163219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13709584268259242212573691 + (284867512368286518225 : Int) * 9) * (123386258414333179913163219 : Int) = (13712148075870556791237716 : Int) * 9 * 13709584268259242212573691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH5)) = N3.frac (13712148075870556791237716) (123386258414333179913163219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123386258414333179913163219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123386258414333179913163219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13712148075870556791237716 : Int) * 123386258414333179913163219 = (13712148075870556791237716 : Int) * 123386258414333179913163219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH5)) = q11EdgeS004G034082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 4 1 q11EdgeS004G034082E2LogH5 q11EdgeS004G034082E2LogH4 q11EdgeS004G034082E2LogH5_exact hBridge32
theorem q11EdgeS004G034082E2LogH3_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 3 3 = q11EdgeS004G034082E2LogH3 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH3 = N3.frac (17089647277584897229756894393418688109509458930071) (119606264150864464745081404419415031958556976140397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E2LogH4 = N3.frac (13712148075870556791237716) (123386258414333179913163219) := rfl
  have hInt19 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123386258414333179913163219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17086609164409209249297343488487861708365282305771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284867512368286518225 : Int) * (13712148075870556791237716 : Int) * (17086609164409209249297343488487861708365282305771 : Int) = (434016167955425779935843561546628734882374900 : Int) * 1246325842569022019324881 * 123386258414333179913163219 := rfl
  have hBridge23 : ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH4) = N3.frac (434016167955425779935843561546628734882374900) (17086609164409209249297343488487861708365282305771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17086609164409209249297343488487861708365282305771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119606264150864464745081404419415031958556976140397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17086609164409209249297343488487861708365282305771 + (434016167955425779935843561546628734882374900 : Int) * 7) * (119606264150864464745081404419415031958556976140397 : Int) = (17089647277584897229756894393418688109509458930071 : Int) * 7 * 17086609164409209249297343488487861708365282305771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH4)) = N3.frac (17089647277584897229756894393418688109509458930071) (119606264150864464745081404419415031958556976140397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119606264150864464745081404419415031958556976140397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119606264150864464745081404419415031958556976140397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17089647277584897229756894393418688109509458930071 : Int) * 119606264150864464745081404419415031958556976140397 = (17089647277584897229756894393418688109509458930071 : Int) * 119606264150864464745081404419415031958556976140397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH4)) = q11EdgeS004G034082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 3 2 q11EdgeS004G034082E2LogH4 q11EdgeS004G034082E2LogH3 q11EdgeS004G034082E2LogH4_exact hBridge32
theorem q11EdgeS004G034082E2LogH2_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 2 4 = q11EdgeS004G034082E2LogH2 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH2 = N3.frac (149092719370895252351003775903558957812920294101867660896422534778721537632) (745341889721795835011614588748837500430716442131728955634727386835056588785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E2LogH3 = N3.frac (17089647277584897229756894393418688109509458930071) (119606264150864464745081404419415031958556976140397) := rfl
  have hInt19 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119606264150864464745081404419415031958556976140397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149068377944359167002322917749767500086143288426345791126945477367011317757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284867512368286518225 : Int) * (17089647277584897229756894393418688109509458930071 : Int) * (149068377944359167002322917749767500086143288426345791126945477367011317757 : Int) = (4868285307217069736171630758291545355401135104373953895411482342043975 : Int) * 1246325842569022019324881 * 119606264150864464745081404419415031958556976140397 := rfl
  have hBridge23 : ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH3) = N3.frac (4868285307217069736171630758291545355401135104373953895411482342043975) (149068377944359167002322917749767500086143288426345791126945477367011317757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149068377944359167002322917749767500086143288426345791126945477367011317757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (745341889721795835011614588748837500430716442131728955634727386835056588785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149068377944359167002322917749767500086143288426345791126945477367011317757 + (4868285307217069736171630758291545355401135104373953895411482342043975 : Int) * 5) * (745341889721795835011614588748837500430716442131728955634727386835056588785 : Int) = (149092719370895252351003775903558957812920294101867660896422534778721537632 : Int) * 5 * 149068377944359167002322917749767500086143288426345791126945477367011317757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH3)) = N3.frac (149092719370895252351003775903558957812920294101867660896422534778721537632) (745341889721795835011614588748837500430716442131728955634727386835056588785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (745341889721795835011614588748837500430716442131728955634727386835056588785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (745341889721795835011614588748837500430716442131728955634727386835056588785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149092719370895252351003775903558957812920294101867660896422534778721537632 : Int) * 745341889721795835011614588748837500430716442131728955634727386835056588785 = (149092719370895252351003775903558957812920294101867660896422534778721537632 : Int) * 745341889721795835011614588748837500430716442131728955634727386835056588785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH3)) = q11EdgeS004G034082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 2 3 q11EdgeS004G034082E2LogH3 q11EdgeS004G034082E2LogH2 q11EdgeS004G034082E2LogH3_exact hBridge32
theorem q11EdgeS004G034082E2LogH1_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 1 5 = q11EdgeS004G034082E2LogH1 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH1 = N3.frac (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837) (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E2LogH2 = N3.frac (149092719370895252351003775903558957812920294101867660896422534778721537632) (745341889721795835011614588748837500430716442131728955634727386835056588785) := rfl
  have hInt19 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (745341889721795835011614588748837500430716442131728955634727386835056588785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185787771741900857399972532984137039731922918001676416208591383513978771428431334052410695307211917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284867512368286518225 : Int) * (149092719370895252351003775903558957812920294101867660896422534778721537632 : Int) * (185787771741900857399972532984137039731922918001676416208591383513978771428431334052410695307211917 : Int) = (8494334415881994851929324246757263693765889518807478229408684296883262531625307499061518268640 : Int) * 1246325842569022019324881 * 745341889721795835011614588748837500430716442131728955634727386835056588785 := rfl
  have hBridge23 : ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH2) = N3.frac (8494334415881994851929324246757263693765889518807478229408684296883262531625307499061518268640) (185787771741900857399972532984137039731922918001676416208591383513978771428431334052410695307211917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185787771741900857399972532984137039731922918001676416208591383513978771428431334052410695307211917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185787771741900857399972532984137039731922918001676416208591383513978771428431334052410695307211917 + (8494334415881994851929324246757263693765889518807478229408684296883262531625307499061518268640 : Int) * 3) * (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 : Int) = (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837 : Int) * 3 * 185787771741900857399972532984137039731922918001676416208591383513978771428431334052410695307211917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH2)) = N3.frac (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837) (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837 : Int) * 557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 = (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837 : Int) * 557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH2)) = q11EdgeS004G034082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 1 4 q11EdgeS004G034082E2LogH2 q11EdgeS004G034082E2LogH1 q11EdgeS004G034082E2LogH2_exact hBridge32
theorem q11EdgeS004G034082E2LogH0_exact : hsum (q11EdgeS004G034082E2LogY ^ 2) 0 6 = q11EdgeS004G034082E2LogH0 := by
  have hBridge1 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt2 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge6 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge8 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E2LogH0 = N3.frac (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652) (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E2LogH1 = N3.frac (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837) (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751) := rfl
  have hInt19 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284867512368286518225 : Int) * (185813254745148503384528320956877311523004215670232838643279609566869421216026209974907879862017837 : Int) * (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) = (17644053214768388286606621368860220893973595704265511928731851605545723284403046805070942869163170738436895537191859775 : Int) * 1246325842569022019324881 * 557363315225702572199917598952411119195768754005029248625774150541936314285294002157232085921635751 := rfl
  have hBridge23 : ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH1) = N3.frac (17644053214768388286606621368860220893973595704265511928731851605545723284403046805070942869163170738436895537191859775) (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 + (17644053214768388286606621368860220893973595704265511928731851605545723284403046805070942869163170738436895537191859775 : Int) * 1) * (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) = (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652 : Int) * 1 * 231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH1)) = N3.frac (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652) (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652 : Int) * 231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 = (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652 : Int) * 231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082E2LogY ^ 2) * q11EdgeS004G034082E2LogH1)) = q11EdgeS004G034082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 0 5 q11EdgeS004G034082E2LogH1 q11EdgeS004G034082E2LogH0 q11EdgeS004G034082E2LogH1_exact hBridge32
theorem q11EdgeS004G034082E2LogP0_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082E2LogP0 := by
  have hBridge1 : q11EdgeS004G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082E2LogP1_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082E2LogP1 := by
  have hBridge1 : q11EdgeS004G034082E2LogP1 = N3.frac (284867512368286518225) (1246325842569022019324881) := rfl
  have hBridge2 : q11EdgeS004G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt4 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge8 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge10 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (284867512368286518225 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1 * 1246325842569022019324881 := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogP0 * (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284867512368286518225 : Int) * 1246325842569022019324881 = (284867512368286518225 : Int) * 1246325842569022019324881 := rfl
  have hBridge19 : (q11EdgeS004G034082E2LogP0 * (q11EdgeS004G034082E2LogY ^ 2)) = q11EdgeS004G034082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 0 q11EdgeS004G034082E2LogP0 q11EdgeS004G034082E2LogP1 q11EdgeS004G034082E2LogP0_exact hBridge19
theorem q11EdgeS004G034082E2LogP2_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082E2LogP2 := by
  have hBridge1 : q11EdgeS004G034082E2LogP2 = N3.frac (81149499602895872435431771906293257150625) (1553328105855382659027031226226169246215025664161) := rfl
  have hBridge2 : q11EdgeS004G034082E2LogP1 = N3.frac (284867512368286518225) (1246325842569022019324881) := rfl
  have hBridge3 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt4 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge8 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge10 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge9.trans hBridge8
  have hInt11 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1553328105855382659027031226226169246215025664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284867512368286518225 : Int) * (284867512368286518225 : Int) * (1553328105855382659027031226226169246215025664161 : Int) = (81149499602895872435431771906293257150625 : Int) * 1246325842569022019324881 * 1246325842569022019324881 := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogP1 * (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (81149499602895872435431771906293257150625) (1553328105855382659027031226226169246215025664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1553328105855382659027031226226169246215025664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1553328105855382659027031226226169246215025664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81149499602895872435431771906293257150625 : Int) * 1553328105855382659027031226226169246215025664161 = (81149499602895872435431771906293257150625 : Int) * 1553328105855382659027031226226169246215025664161 := rfl
  have hBridge19 : (q11EdgeS004G034082E2LogP1 * (q11EdgeS004G034082E2LogY ^ 2)) = q11EdgeS004G034082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 1 q11EdgeS004G034082E2LogP1 q11EdgeS004G034082E2LogP2 q11EdgeS004G034082E2LogP1_exact hBridge19
theorem q11EdgeS004G034082E2LogP3_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082E2LogP3 := by
  have hBridge1 : q11EdgeS004G034082E2LogP3 = N3.frac (23116856081808201840202370495166175706785867636798265632640625) (1935952960316352818211985944802175325794068680861633650999291913857289841) := rfl
  have hBridge2 : q11EdgeS004G034082E2LogP2 = N3.frac (81149499602895872435431771906293257150625) (1553328105855382659027031226226169246215025664161) := rfl
  have hBridge3 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt4 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge8 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge10 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge9.trans hBridge8
  have hInt11 : (1553328105855382659027031226226169246215025664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1935952960316352818211985944802175325794068680861633650999291913857289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81149499602895872435431771906293257150625 : Int) * (284867512368286518225 : Int) * (1935952960316352818211985944802175325794068680861633650999291913857289841 : Int) = (23116856081808201840202370495166175706785867636798265632640625 : Int) * 1553328105855382659027031226226169246215025664161 * 1246325842569022019324881 := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogP2 * (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (23116856081808201840202370495166175706785867636798265632640625) (1935952960316352818211985944802175325794068680861633650999291913857289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1935952960316352818211985944802175325794068680861633650999291913857289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1935952960316352818211985944802175325794068680861633650999291913857289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23116856081808201840202370495166175706785867636798265632640625 : Int) * 1935952960316352818211985944802175325794068680861633650999291913857289841 = (23116856081808201840202370495166175706785867636798265632640625 : Int) * 1935952960316352818211985944802175325794068680861633650999291913857289841 := rfl
  have hBridge19 : (q11EdgeS004G034082E2LogP2 * (q11EdgeS004G034082E2LogY ^ 2)) = q11EdgeS004G034082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 2 q11EdgeS004G034082E2LogP2 q11EdgeS004G034082E2LogP3 q11EdgeS004G034082E2LogP2_exact hBridge19
theorem q11EdgeS004G034082E2LogP4_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082E2LogP4 := by
  have hBridge1 : q11EdgeS004G034082E2LogP4 = N3.frac (6585241285800397358089829277436365359203151674296787274277582970438892693937890625) (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921) := rfl
  have hBridge2 : q11EdgeS004G034082E2LogP3 = N3.frac (23116856081808201840202370495166175706785867636798265632640625) (1935952960316352818211985944802175325794068680861633650999291913857289841) := rfl
  have hBridge3 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt4 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge8 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge10 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge9.trans hBridge8
  have hInt11 : (1935952960316352818211985944802175325794068680861633650999291913857289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23116856081808201840202370495166175706785867636798265632640625 : Int) * (284867512368286518225 : Int) * (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 : Int) = (6585241285800397358089829277436365359203151674296787274277582970438892693937890625 : Int) * 1935952960316352818211985944802175325794068680861633650999291913857289841 * 1246325842569022019324881 := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogP3 * (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (6585241285800397358089829277436365359203151674296787274277582970438892693937890625) (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6585241285800397358089829277436365359203151674296787274277582970438892693937890625 : Int) * 2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 = (6585241285800397358089829277436365359203151674296787274277582970438892693937890625 : Int) * 2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 := rfl
  have hBridge19 : (q11EdgeS004G034082E2LogP3 * (q11EdgeS004G034082E2LogY ^ 2)) = q11EdgeS004G034082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 3 q11EdgeS004G034082E2LogP3 q11EdgeS004G034082E2LogP4 q11EdgeS004G034082E2LogP3_exact hBridge19
theorem q11EdgeS004G034082E2LogP5_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082E2LogP5 := by
  have hBridge1 : q11EdgeS004G034082E2LogP5 = N3.frac (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625) (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401) := rfl
  have hBridge2 : q11EdgeS004G034082E2LogP4 = N3.frac (6585241285800397358089829277436365359203151674296787274277582970438892693937890625) (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921) := rfl
  have hBridge3 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt4 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge8 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge10 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge9.trans hBridge8
  have hInt11 : (2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6585241285800397358089829277436365359203151674296787274277582970438892693937890625 : Int) * (284867512368286518225 : Int) * (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 : Int) = (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625 : Int) * 2412828204440270875324318610183597918596401532489304106605082902778945083486121221459879159833921 * 1246325842569022019324881 := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogP4 * (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625) (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625 : Int) * 3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 = (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625 : Int) * 3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 := rfl
  have hBridge19 : (q11EdgeS004G034082E2LogP4 * (q11EdgeS004G034082E2LogY ^ 2)) = q11EdgeS004G034082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 4 q11EdgeS004G034082E2LogP4 q11EdgeS004G034082E2LogP5 q11EdgeS004G034082E2LogP4_exact hBridge19
theorem q11EdgeS004G034082E2LogP6_exact : (q11EdgeS004G034082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082E2LogP6 := by
  have hBridge1 : q11EdgeS004G034082E2LogP6 = N3.frac (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625) (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281) := rfl
  have hBridge2 : q11EdgeS004G034082E2LogP5 = N3.frac (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625) (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401) := rfl
  have hBridge3 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hInt4 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge8 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge10 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge9.trans hBridge8
  have hInt11 : (3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1875921303430895708829373214100446899570894672155490330990059668709676044108557275246651302682119140625 : Int) * (284867512368286518225 : Int) * (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 : Int) = (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625 : Int) * 3007170144873321114571288153184043148096292400868801818201913155207845987507222307283175076680165286060310433432503088401 * 1246325842569022019324881 := rfl
  have hBridge15 : (q11EdgeS004G034082E2LogP5 * (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625) (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625 : Int) * 3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 = (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625 : Int) * 3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 := rfl
  have hBridge19 : (q11EdgeS004G034082E2LogP5 * (q11EdgeS004G034082E2LogY ^ 2)) = q11EdgeS004G034082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2LogY ^ 2) 5 q11EdgeS004G034082E2LogP5 q11EdgeS004G034082E2LogP6 q11EdgeS004G034082E2LogP5_exact hBridge19
def q11EdgeS004G034082E2LogPositive : QI := ⟨((33248233447 : Rat) / 1099511627776), ((33248233449 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082E2LogPositive_exact : logPos q11EdgeS004G034082E2LogArgument q11EdgeS004G034082E2LogK = q11EdgeS004G034082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082E2LogArgument q11EdgeS004G034082E2LogK q11EdgeS004G034082E2LogDown q11EdgeS004G034082E2LogUp q11EdgeS004G034082E2LogY q11EdgeS004G034082E2LogH0 q11EdgeS004G034082E2LogP6 q11EdgeS004G034082E2LogPositive
    q11EdgeS004G034082E2LogDown_exact q11EdgeS004G034082E2LogUp_exact q11EdgeS004G034082E2LogY_exact q11EdgeS004G034082E2LogH0_exact q11EdgeS004G034082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E2LogDown = N3.frac (566633832503) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082E2LogUp = N3.frac (1133267665007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082E2LogY = N3.frac (16878018615) (1116389646391) := rfl
  have hBridge7 : q11EdgeS004G034082E2LogH0 = N3.frac (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652) (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877) := rfl
  have hBridge8 : q11EdgeS004G034082E2LogP6 = N3.frac (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625) (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566633832503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566633832502 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116389646391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116389646390 rfl
  have hInt15 : (0 : Int) * 1116389646391 ≤ (16878018615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16878018615 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16878018615 : Int) * (231569745208460494210275794416540182624308488462602005513476044802609686761340520707609551847241890197382340269839929666652 : Int) * (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) = (3908438470299203276773134582446278266228578219774309380392781317535020293737224370856826988229556259159205163346622455984043200726980 : Int) * 1116389646391 * 231552101155245725821989187795171322403414514866897740001547312951004141038056117660804480904372727026643903374302737806877 := rfl
  have hBridge21 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0) = N3.frac (3908438470299203276773134582446278266228578219774309380392781317535020293737224370856826988229556259159205163346622455984043200726980) (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3908438470299203276773134582446278266228578219774309380392781317535020293737224370856826988229556259159205163346622455984043200726980 : Int) * (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) = (7816876940598406553546269164892556532457156439548618760785562635070040587474448741713653976459112518318410326693244911968086401453960 : Int) * 1 * 258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) = N3.frac (7816876940598406553546269164892556532457156439548618760785562635070040587474448741713653976459112518318410326693244911968086401453960) (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4184132233957441095028385435122268904658476363242922993224916460221542557491912815015839217838039875425212430431130009674394257440446196321842426251906390871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16878018615 : Int) * (534389035107032849810368307518100877999005696930451253085543184374851557485290537561444825755196392832880137265410400390625 : Int) * (4184132233957441095028385435122268904658476363242922993224916460221542557491912815015839217838039875425212430431130009674394257440446196321842426251906390871 : Int) = (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * 1116389646391 * 3747913864557649949743751300227001698894042500798464387955024875366076112124544959435374536516266142123779934143828538718064480151657537481805281 := rfl
  have hBridge31 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) = N3.frac (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375) (4184132233957441095028385435122268904658476363242922993224916460221542557491912815015839217838039875425212430431130009674394257440446196321842426251906390871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116389646391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16878018615 : Int) * (16878018615 : Int) * (1246325842569022019324881 : Int) = (284867512368286518225 : Int) * 1116389646391 * 1116389646391 := rfl
  have hBridge36 : (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) = N3.frac (284867512368286518225) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082E2LogY ^ 2) = (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogY) := pow_two q11EdgeS004G034082E2LogY
  have hBridge38 : (q11EdgeS004G034082E2LogY ^ 2) = N3.frac (284867512368286518225) (1246325842569022019324881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246325842569022019324881 - (284867512368286518225 : Int) * 1) * (1246325842569022019324881 : Int) = (1246040975056653732806656 : Int) * 1 * 1246325842569022019324881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2)) = N3.frac (1246040975056653732806656) (1246325842569022019324881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4184132233957441095028385435122268904658476363242922993224916460221542557491912815015839217838039875425212430431130009674394257440446196321842426251906390871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246325842569022019324881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4183175884261240834731165456405260191261519409372686727753345426736137066873709928110326068122189834036982220902979939139438325461438508325161936451478224896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246040975056653732806656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * 1246325842569022019324881 * (4183175884261240834731165456405260191261519409372686727753345426736137066873709928110326068122189834036982220902979939139438325461438508325161936451478224896 : Int) = (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * 4184132233957441095028385435122268904658476363242922993224916460221542557491912815015839217838039875425212430431130009674394257440446196321842426251906390871 * (1246040975056653732806656 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))) = N3.frac (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375) (4183175884261240834731165456405260191261519409372686727753345426736137066873709928110326068122189834036982220902979939139438325461438508325161936451478224896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4183175884261240834731165456405260191261519409372686727753345426736137066873709928110326068122189834036982220902979939139438325461438508325161936451478224896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * (2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 : Int) = (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * 1 * 4183175884261240834731165456405260191261519409372686727753345426736137066873709928110326068122189834036982220902979939139438325461438508325161936451478224896 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2)))) = N3.frac (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375) (2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G034082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G034082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G034082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133267665007 : Int) * 549755813888 - (566633832503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G034082E2LogUp - q11EdgeS004G034082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133267665006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566633832503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133267665006 : Int) = (1 : Int) * 1099511627776 * (566633832503 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082E2LogUp - q11EdgeS004G034082E2LogDown) / q11EdgeS004G034082E2LogDown) = N3.frac (1) (1133267665006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7816876940598406553546269164892556532457156439548618760785562635070040587474448741713653976459112518318410326693244911968086401453960 : Int) * 2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 - (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * 258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907) * (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) = (4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005 : Int) * 258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 * 2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) = N3.frac (4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005) (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005 : Int) * 1 + (0 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) * (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) = (4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogK : Rat) * L2.lo)) = N3.frac (4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005) (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7816876940598406553546269164892556532457156439548618760785562635070040587474448741713653976459112518318410326693244911968086401453960 : Int) * 2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 + (9019428082188388956515895514296551068315062104283204609927874053265121725098476281645422475391636151214203540829351933407572021484375 : Int) * 258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907) * (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) = (4870074482480555421501872329833408071784971904816069137055538192217275085256437241971783018187988136313184445294693952440478839919645591729045265260637075755 : Int) * 258502368329797838445124647174876605555211786503252780391484460498227727721852160869359804517420980610939356123513805176402600878030907 * 2091587942130620417365582728202630095630759704686343363876672713368068533436854964055163034061094917018491110451489969569719162730719254162580968225739112448 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) = N3.frac (4870074482480555421501872329833408071784971904816069137055538192217275085256437241971783018187988136313184445294693952440478839919645591729045265260637075755) (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133267665006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4870074482480555421501872329833408071784971904816069137055538192217275085256437241971783018187988136313184445294693952440478839919645591729045265260637075755 : Int) * 1133267665006 + (1 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) * (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) = (4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 * 1133267665006 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogUp - q11EdgeS004G034082E2LogDown) / q11EdgeS004G034082E2LogDown)) = N3.frac (4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171) (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171 : Int) * 1 + (0 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) * (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Int) = (4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogUp - q11EdgeS004G034082E2LogDown) / q11EdgeS004G034082E2LogDown)) + ((q11EdgeS004G034082E2LogK : Rat) * L2.hi)) = N3.frac (4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171) (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (33248233447 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 ≤ (4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156088332091887241868457622913260211603859006211047883901832625989803243821735209913615567341232099175389896448808466132447385837967075258002612933350725255168 rfl
  have hInt114 : (4870074482480555421500483337908751059885668456906867468191017672653215471746508349367580189442322970965811050233483640473191852574357871531300499169328482005 : Int) * 1099511627776 < ((33248233447 : Int)+1) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4963939452170530268692247158342305759709491049800555116671172939538033252902622318631986281472209435033919055956261524420989692298307312516121620031186403327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogK : Rat) * L2.lo))) = N3.frac (33248233447) 1099511627776 := root129_rdn_cert (33248233447 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((33248233449 : Int)-1) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 < (4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151291154302068488129773890211127760239873331324377792581420434269733139102481215067521040432908235087936918561380997945582822777013759609550422936731399487487 rfl
  have hInt118 : (4870074482622668601394995895710310708618205032969045334864844418060794552102145012407078712969534541287171795565187985642371848538802670986707169957240912171 : Int) * 1099511627776 ≤ (33248233449 : Int) * 161052271544057772137149870071602517363568497260848439018503798929341277074637832232247553622704308610423815504764727656868375530265382570518734553381911658496 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9761117241989284007375979860474757123695165936470646437083364659608137972156617164726513189796073522486896943383729711285552753251622960968311616650512171008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogUp - q11EdgeS004G034082E2LogDown) / q11EdgeS004G034082E2LogDown)) + ((q11EdgeS004G034082E2LogK : Rat) * L2.hi))) = N3.frac (33248233449) 1099511627776 := root129_rup_cert (33248233449 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082E2LogPositive.lo = N3.frac (33248233447) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G034082E2LogPositive.hi = N3.frac (33248233449) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (33248233447 : Int) * 1099511627776 = (33248233447 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogK : Rat) * L2.lo))) = q11EdgeS004G034082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (33248233449 : Int) * 1099511627776 = (33248233449 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E2LogY * q11EdgeS004G034082E2LogP6) / ((1 : Rat) - (q11EdgeS004G034082E2LogY ^ 2))))) + ((q11EdgeS004G034082E2LogUp - q11EdgeS004G034082E2LogDown) / q11EdgeS004G034082E2LogDown)) + ((q11EdgeS004G034082E2LogK : Rat) * L2.hi))) = q11EdgeS004G034082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082E2LogValue : QI := ⟨((33248233447 : Rat) / 1099511627776), ((33248233449 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082E2LogValue_exact : logI q11EdgeS004G034082E2LogArgument = q11EdgeS004G034082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082E2LogArgument q11EdgeS004G034082E2LogK q11EdgeS004G034082E2LogPositive q11EdgeS004G034082E2LogValue q11EdgeS004G034082E2LogK_exact q11EdgeS004G034082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E2LogArgument = N3.frac (72949717475306952355362893371430427803521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (72949717475306952355362893371430427803521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72949717475306952355362893371430427803520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082E2LogPositive.lo = N3.frac (33248233447) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082E2LogPositive.hi = N3.frac (33248233449) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G034082E2LogValue.lo = N3.frac (33248233447) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082E2LogValue.hi = N3.frac (33248233449) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33248233447 : Int) * 1099511627776 = (33248233447 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082E2LogPositive.lo = q11EdgeS004G034082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33248233449 : Int) * 1099511627776 = (33248233449 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G034082E2LogPositive.hi = q11EdgeS004G034082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082E2AtanMagnitude : Rat := ((60717275109199259711 : Rat) / 263178893490000000000)
def q11EdgeS004G034082E2AtanReduced : Rat := ((60717275109199259711 : Rat) / 263178893490000000000)
def q11EdgeS004G034082E2AtanRatio : Rat := ((-20309793053202961156 : Rat) / 1113432849069199259711)
def q11EdgeS004G034082E2AtanDown : Rat := ((-20055860251 : Rat) / 1099511627776)
def q11EdgeS004G034082E2AtanUp : Rat := ((-10027930125 : Rat) / 549755813888)
def q11EdgeS004G034082E2AtanIndex : Nat := 1
theorem q11EdgeS004G034082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082E2AtanArgument = q11EdgeS004G034082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082E2AtanArgument = N3.frac (-60717275109199259711) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-60717275109199259711 : Int) * 1 < (0 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60717275109199259710 rfl
  have hBridge6 : q11EdgeS004G034082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G034082E2AtanArgument) = N3.frac (60717275109199259711) (263178893490000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-60717275109199259711) (263178893490000000000))
  have hBridge8 : q11EdgeS004G034082E2AtanMagnitude = N3.frac (60717275109199259711) (263178893490000000000) := rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60717275109199259711 : Int) * 263178893490000000000 = (60717275109199259711 : Int) * 263178893490000000000 := rfl
  have hBridge12 : (-q11EdgeS004G034082E2AtanArgument) = q11EdgeS004G034082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G034082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082E2AtanMagnitude = q11EdgeS004G034082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G034082E2AtanMagnitude = N3.frac (60717275109199259711) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (60717275109199259711 : Int) * 1 ≤ (1 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202461618380800740289 rfl
  have hBridge6 : q11EdgeS004G034082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082E2AtanReduced = N3.frac (60717275109199259711) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (60717275109199259711 : Int) * 263178893490000000000 = (60717275109199259711 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082E2AtanMagnitude = q11EdgeS004G034082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082E2AtanIndex_exact : atIdx q11EdgeS004G034082E2AtanReduced = q11EdgeS004G034082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G034082E2AtanReduced = N3.frac (60717275109199259711) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt12 : (1 : Int) * 263178893490000000000 ≤ (60717275109199259711 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222559307383594077688 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (60717275109199259711 : Int) * 8 < (3 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303798479596405922311 rfl
  have hBridge25 : q11EdgeS004G034082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G034082E2AtanIndex]
theorem q11EdgeS004G034082E2AtanRatio_exact : (q11EdgeS004G034082E2AtanReduced - (q11EdgeS004G034082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082E2AtanReduced * ((q11EdgeS004G034082E2AtanIndex : Rat) / 4)) = q11EdgeS004G034082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G034082E2AtanReduced = N3.frac (60717275109199259711) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G034082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G034082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60717275109199259711 : Int) * 4 - (1 : Int) * 263178893490000000000) * (263178893490000000000 : Int) = (-5077448263300740289 : Int) * 263178893490000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082E2AtanReduced - ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5077448263300740289) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052715573960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60717275109199259711 : Int) * (1 : Int) * (1052715573960000000000 : Int) = (60717275109199259711 : Int) * 263178893490000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082E2AtanReduced * ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (60717275109199259711) (1052715573960000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1052715573960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1052715573960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1052715573960000000000 + (60717275109199259711 : Int) * 1) * (1052715573960000000000 : Int) = (1113432849069199259711 : Int) * 1 * 1052715573960000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082E2AtanReduced * ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1113432849069199259711) (1052715573960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1052715573960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1113432849069199259711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1113432849069199259711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5077448263300740289 : Int) * 1052715573960000000000 * (1113432849069199259711 : Int) = (-20309793053202961156 : Int) * 263178893490000000000 * (1113432849069199259711 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082E2AtanReduced - ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082E2AtanReduced * ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20309793053202961156) (1113432849069199259711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082E2AtanRatio = N3.frac (-20309793053202961156) (1113432849069199259711) := rfl
  have hInt35 : (1113432849069199259711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1113432849069199259711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20309793053202961156 : Int) * 1113432849069199259711 = (-20309793053202961156 : Int) * 1113432849069199259711 := rfl
  have hBridge38 : ((q11EdgeS004G034082E2AtanReduced - ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082E2AtanReduced * ((q11EdgeS004G034082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082E2AtanDown_exact : rdn q11EdgeS004G034082E2AtanRatio = q11EdgeS004G034082E2AtanDown := by
  have hBridge1 : q11EdgeS004G034082E2AtanRatio = N3.frac (-20309793053202961156) (1113432849069199259711) := rfl
  have hInt2 : 0 < (1113432849069199259711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20055860251 : Int) * 1113432849069199259711 ≤ (-20309793053202961156 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83750990099611978405 rfl
  have hInt4 : (-20309793053202961156 : Int) * 1099511627776 < ((-20055860251 : Int)+1) * 1113432849069199259711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029681858969587281305 rfl
  have hBridge5 : (rdn q11EdgeS004G034082E2AtanRatio) = N3.frac (-20055860251) 1099511627776 := root129_rdn_cert (-20055860251 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20055860251 : Int) * 1099511627776 = (-20055860251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082E2AtanRatio) = q11EdgeS004G034082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082E2AtanUp_exact : rup q11EdgeS004G034082E2AtanRatio = q11EdgeS004G034082E2AtanUp := by
  have hBridge1 : q11EdgeS004G034082E2AtanRatio = N3.frac (-20309793053202961156) (1113432849069199259711) := rfl
  have hInt2 : 0 < (1113432849069199259711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20055860250 : Int)-1) * 1113432849069199259711 < (-20309793053202961156 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83750990099611978404 rfl
  have hInt4 : (-20309793053202961156 : Int) * 1099511627776 ≤ (-20055860250 : Int) * 1113432849069199259711 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029681858969587281306 rfl
  have hBridge5 : (rup q11EdgeS004G034082E2AtanRatio) = N3.frac (-20055860250) 1099511627776 := root129_rup_cert (-20055860250 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082E2AtanUp = N3.frac (-10027930125) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20055860250 : Int) * 549755813888 = (-10027930125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082E2AtanRatio) = q11EdgeS004G034082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082E2AtanH0 : Rat := ((1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G034082E2AtanH1 : Rat := ((352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G034082E2AtanH2 : Rat := ((174876299303660925146864878899430349635944763248218834822520366983729696299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G034082E2AtanH3 : Rat := ((144651229087964491268378620651332675083653451821135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G034082E2AtanH4 : Rat := ((13294563877987252145720927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G034082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082E2AtanP1 : Rat := ((402237530407641783001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G034082E2AtanP2 : Rat := ((161795030868438548004408278308234372566001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G034082E2AtanP3 : Rat := ((65080033648748891369991738143573293659581295710529167192349001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G034082E2AtanP4 : Rat := ((26177632013718982609244866702263200739079960377520734914957439943712309893101132001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G034082E2AtanP5 : Rat := ((10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G034082E2AtanP6 : Rat := ((4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G034082E2AtanH6_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 6 0 = q11EdgeS004G034082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082E2AtanH5_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 5 1 = q11EdgeS004G034082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-402237530407641783001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH6)) = q11EdgeS004G034082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E2AtanDown ^ 2) 5 0 q11EdgeS004G034082E2AtanH6 q11EdgeS004G034082E2AtanH5 q11EdgeS004G034082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8eb8a2e422d26054 : q11EdgeS004G034082E2AtanH4 = N3.frac (13294563877987252145720927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanH4_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 4 2 = q11EdgeS004G034082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH4 = N3.frac (13294563877987252145720927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8eb8a2e422d26054
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-402237530407641783001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-402237530407641783001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH5) = N3.frac (-402237530407641783001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-402237530407641783001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294563877987252145720927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH5)) = N3.frac (13294563877987252145720927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294563877987252145720927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294563877987252145720927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH5)) = q11EdgeS004G034082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E2AtanDown ^ 2) 4 1 q11EdgeS004G034082E2AtanH5 q11EdgeS004G034082E2AtanH4 q11EdgeS004G034082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0d001a8500ccba3 : q11EdgeS004G034082E2AtanH3 = N3.frac (144651229087964491268378620651332675083653451821135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanH3_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 3 3 = q11EdgeS004G034082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH3 = N3.frac (144651229087964491268378620651332675083653451821135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0d001a8500ccba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E2AtanH4 = N3.frac (13294563877987252145720927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8eb8a2e422d26054
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-402237530407641783001 : Int) * (13294563877987252145720927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5347572542128233398025398225620551754838561927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH4) = N3.frac (-5347572542128233398025398225620551754838561927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5347572542128233398025398225620551754838561927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144651229087964491268378620651332675083653451821135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH4)) = N3.frac (144651229087964491268378620651332675083653451821135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144651229087964491268378620651332675083653451821135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144651229087964491268378620651332675083653451821135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH4)) = q11EdgeS004G034082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E2AtanDown ^ 2) 3 2 q11EdgeS004G034082E2AtanH4 q11EdgeS004G034082E2AtanH3 q11EdgeS004G034082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc35fe4f29234c84 : q11EdgeS004G034082E2AtanH2 = N3.frac (174876299303660925146864878899430349635944763248218834822520366983729696299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanH2_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 2 4 = q11EdgeS004G034082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH2 = N3.frac (174876299303660925146864878899430349635944763248218834822520366983729696299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc35fe4f29234c84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E2AtanH3 = N3.frac (144651229087964491268378620651332675083653451821135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0d001a8500ccba3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-402237530407641783001 : Int) * (144651229087964491268378620651332675083653451821135 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-8312021879824696376314734823716686195228508493488406303729388847932305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH3) = N3.frac (-8312021879824696376314734823716686195228508493488406303729388847932305) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-8312021879824696376314734823716686195228508493488406303729388847932305 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174876299303660925146864878899430349635944763248218834822520366983729696299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH3)) = N3.frac (174876299303660925146864878899430349635944763248218834822520366983729696299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174876299303660925146864878899430349635944763248218834822520366983729696299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174876299303660925146864878899430349635944763248218834822520366983729696299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH3)) = q11EdgeS004G034082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E2AtanDown ^ 2) 2 3 q11EdgeS004G034082E2AtanH3 q11EdgeS004G034082E2AtanH2 q11EdgeS004G034082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50896b361f019ff5 : q11EdgeS004G034082E2AtanH1 = N3.frac (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanH1_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 1 5 = q11EdgeS004G034082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH1 = N3.frac (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50896b361f019ff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E2AtanH2 = N3.frac (174876299303660925146864878899430349635944763248218834822520366983729696299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc35fe4f29234c84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-402237530407641783001 : Int) * (174876299303660925146864878899430349635944763248218834822520366983729696299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-70341810758732176941350690385857179264388551074207675548141322954711893012844327226356590813299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH2) = N3.frac (-70341810758732176941350690385857179264388551074207675548141322954711893012844327226356590813299) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-70341810758732176941350690385857179264388551074207675548141322954711893012844327226356590813299 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH2)) = N3.frac (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH2)) = q11EdgeS004G034082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E2AtanDown ^ 2) 1 4 q11EdgeS004G034082E2AtanH2 q11EdgeS004G034082E2AtanH1 q11EdgeS004G034082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0802700206333be0 : q11EdgeS004G034082E2AtanH0 = N3.frac (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanH0_exact : hsum (-q11EdgeS004G034082E2AtanDown ^ 2) 0 6 = q11EdgeS004G034082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge8 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (-402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E2AtanH0 = N3.frac (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0802700206333be0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E2AtanH1 = N3.frac (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50896b361f019ff5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-402237530407641783001 : Int) * (352367519116191431418237230827590241730181857637773499365713723967711542860792846426562387753721741 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-141735440685164348144999367473898389608610965830149574687765594305100775757947929873712009494789144558230787774857924741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH1) = N3.frac (-141735440685164348144999367473898389608610965830149574687765594305100775757947929873712009494789144558230787774857924741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-141735440685164348144999367473898389608610965830149574687765594305100775757947929873712009494789144558230787774857924741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH1)) = N3.frac (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082E2AtanDown ^ 2)) * q11EdgeS004G034082E2AtanH1)) = q11EdgeS004G034082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E2AtanDown ^ 2) 0 5 q11EdgeS004G034082E2AtanH1 q11EdgeS004G034082E2AtanH0 q11EdgeS004G034082E2AtanH1_exact hBridge33
theorem q11EdgeS004G034082E2AtanP0_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_55f18289ec556af2 : q11EdgeS004G034082E2AtanP1 = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanP1_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP1 = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55f18289ec556af2
  have hBridge2 : q11EdgeS004G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge10 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (402237530407641783001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2AtanP0 * (q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402237530407641783001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (402237530407641783001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E2AtanP0 * (q11EdgeS004G034082E2AtanDown ^ 2)) = q11EdgeS004G034082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2AtanDown ^ 2) 0 q11EdgeS004G034082E2AtanP0 q11EdgeS004G034082E2AtanP1 q11EdgeS004G034082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b5c6be0d8617d99 : q11EdgeS004G034082E2AtanP2 = N3.frac (161795030868438548004408278308234372566001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanP2_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP2 = N3.frac (161795030868438548004408278308234372566001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b5c6be0d8617d99
  have hBridge2 : q11EdgeS004G034082E2AtanP1 = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55f18289ec556af2
  have hBridge3 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge10 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402237530407641783001 : Int) * (402237530407641783001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (161795030868438548004408278308234372566001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2AtanP1 * (q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (161795030868438548004408278308234372566001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161795030868438548004408278308234372566001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (161795030868438548004408278308234372566001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E2AtanP1 * (q11EdgeS004G034082E2AtanDown ^ 2)) = q11EdgeS004G034082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2AtanDown ^ 2) 1 q11EdgeS004G034082E2AtanP1 q11EdgeS004G034082E2AtanP2 q11EdgeS004G034082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_efede88ce79369c5 : q11EdgeS004G034082E2AtanP3 = N3.frac (65080033648748891369991738143573293659581295710529167192349001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanP3_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP3 = N3.frac (65080033648748891369991738143573293659581295710529167192349001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efede88ce79369c5
  have hBridge2 : q11EdgeS004G034082E2AtanP2 = N3.frac (161795030868438548004408278308234372566001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b5c6be0d8617d99
  have hBridge3 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge10 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161795030868438548004408278308234372566001 : Int) * (402237530407641783001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (65080033648748891369991738143573293659581295710529167192349001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2AtanP2 * (q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (65080033648748891369991738143573293659581295710529167192349001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65080033648748891369991738143573293659581295710529167192349001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (65080033648748891369991738143573293659581295710529167192349001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E2AtanP2 * (q11EdgeS004G034082E2AtanDown ^ 2)) = q11EdgeS004G034082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2AtanDown ^ 2) 2 q11EdgeS004G034082E2AtanP2 q11EdgeS004G034082E2AtanP3 q11EdgeS004G034082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_982b704b200a0bcb : q11EdgeS004G034082E2AtanP4 = N3.frac (26177632013718982609244866702263200739079960377520734914957439943712309893101132001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanP4_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP4 = N3.frac (26177632013718982609244866702263200739079960377520734914957439943712309893101132001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_982b704b200a0bcb
  have hBridge2 : q11EdgeS004G034082E2AtanP3 = N3.frac (65080033648748891369991738143573293659581295710529167192349001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efede88ce79369c5
  have hBridge3 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge10 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65080033648748891369991738143573293659581295710529167192349001 : Int) * (402237530407641783001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26177632013718982609244866702263200739079960377520734914957439943712309893101132001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2AtanP3 * (q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (26177632013718982609244866702263200739079960377520734914957439943712309893101132001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26177632013718982609244866702263200739079960377520734914957439943712309893101132001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26177632013718982609244866702263200739079960377520734914957439943712309893101132001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E2AtanP3 * (q11EdgeS004G034082E2AtanDown ^ 2)) = q11EdgeS004G034082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2AtanDown ^ 2) 3 q11EdgeS004G034082E2AtanP3 q11EdgeS004G034082E2AtanP4 q11EdgeS004G034082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_711a3bed10f2e2cf : q11EdgeS004G034082E2AtanP5 = N3.frac (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanP5_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP5 = N3.frac (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_711a3bed10f2e2cf
  have hBridge2 : q11EdgeS004G034082E2AtanP4 = N3.frac (26177632013718982609244866702263200739079960377520734914957439943712309893101132001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_982b704b200a0bcb
  have hBridge3 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge10 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26177632013718982609244866702263200739079960377520734914957439943712309893101132001 : Int) * (402237530407641783001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2AtanP4 * (q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E2AtanP4 * (q11EdgeS004G034082E2AtanDown ^ 2)) = q11EdgeS004G034082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2AtanDown ^ 2) 4 q11EdgeS004G034082E2AtanP4 q11EdgeS004G034082E2AtanP5 q11EdgeS004G034082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_364edc7247b64dea : q11EdgeS004G034082E2AtanP6 = N3.frac (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanP6_exact : (q11EdgeS004G034082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G034082E2AtanP6 = N3.frac (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_364edc7247b64dea
  have hBridge2 : q11EdgeS004G034082E2AtanP5 = N3.frac (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_711a3bed10f2e2cf
  have hBridge3 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20055860251 : Int) * (-20055860251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (402237530407641783001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E2AtanDown ^ 2) = (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanDown) := pow_two q11EdgeS004G034082E2AtanDown
  have hBridge10 : (q11EdgeS004G034082E2AtanDown ^ 2) = N3.frac (402237530407641783001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10529626053118346267672074511289884003898843886019543964578226158663303484680826460102194688099098915001 : Int) * (402237530407641783001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E2AtanP5 * (q11EdgeS004G034082E2AtanDown ^ 2)) = N3.frac (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E2AtanP5 * (q11EdgeS004G034082E2AtanDown ^ 2)) = q11EdgeS004G034082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E2AtanDown ^ 2) 5 q11EdgeS004G034082E2AtanP5 q11EdgeS004G034082E2AtanP6 q11EdgeS004G034082E2AtanP5_exact hBridge19
def q11EdgeS004G034082E2AtanSeries : QI := ⟨((-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397 : Rat) / (6435 * 2 ^ 520)), ((-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G034082E2AtanShifted : QI := ⟨((477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Rat) / (613689422607421875 * 2 ^ 520)), ((477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G034082E2AtanPositive : QI := ⟨((477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Rat) / (613689422607421875 * 2 ^ 520)), ((477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G034082E2AtanValue : QI := ⟨((-249303252321 : Rat) / 1099511627776), ((-249303252319 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d754188735998e52 : q11EdgeS004G034082E2AtanSeries.lo = N3.frac (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_651b358fe1478fee : q11EdgeS004G034082E2AtanSeries.hi = N3.frac (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanSeries_exact : atser q11EdgeS004G034082E2AtanRatio = q11EdgeS004G034082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082E2AtanRatio q11EdgeS004G034082E2AtanDown q11EdgeS004G034082E2AtanUp q11EdgeS004G034082E2AtanH0 q11EdgeS004G034082E2AtanP6 q11EdgeS004G034082E2AtanSeries
    q11EdgeS004G034082E2AtanDown_exact q11EdgeS004G034082E2AtanUp_exact q11EdgeS004G034082E2AtanH0_exact q11EdgeS004G034082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E2AtanDown = N3.frac (-20055860251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082E2AtanUp = N3.frac (-10027930125) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082E2AtanH0 = N3.frac (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0802700206333be0
  have hBridge7 : q11EdgeS004G034082E2AtanP6 = N3.frac (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_364edc7247b64dea
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20055860251 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20055860250 rfl
  have hBridge11 : q11EdgeS004G034082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-20055860251 : Int) * (1278071954212334587531534990774016979403595756484635489276488615893315472122578443411800737864173437416213839338735151296379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-25632832504405053267986192830480258860819661818952476401604264780348752633946519602852187242862546680445879283309838445501518706331129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanH0) = N3.frac (-25632832504405053267986192830480258860819661818952476401604264780348752633946519602852187242862546680445879283309838445501518706331129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082E2AtanDown) = N3.frac (20055860251) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20055860251) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20055860251 : Int) * (4235410779722287939020079110015558115073515354291896453377907700295691793577736628994218926514419774125629944622472185698001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) = N3.frac (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) / (13 : Rat)) = N3.frac (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-25632832504405053267986192830480258860819661818952476401604264780348752633946519602852187242862546680445879283309838445501518706331129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanH0) - (((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) / (13 : Rat))) = N3.frac (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-25632832504405053267986192830480258860819661818952476401604264780348752633946519602852187242862546680445879283309838445501518706331129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (84944806703689151494969516513436487991683400536981028330709853727907185989362625135991889477072441526214619886689171110493628946058251 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-402846509577621028624896367664393514368330282931924789109506717060152187536695344127599591291855344562736619007474810799552292646327898930064069856025686750907 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanH0) + (((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) / (13 : Rat))) = N3.frac (-402846509577621028624896367664393514368330282931924789109506717060152187536695344127599591291855344562736619007474810799552292646327898930064069856025686750907) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10027930125 : Int) * 1099511627776 - (-20055860251 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G034082E2AtanUp - q11EdgeS004G034082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-402846509577621028624896367664393514368330282931924789109506717060152187536695344127599591291855344562736619007474810799552292646327898930064069856025686750907 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanH0) + (((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G034082E2AtanUp - q11EdgeS004G034082E2AtanDown)) = N3.frac (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082E2AtanSeries.lo = N3.frac (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d754188735998e52
  have hBridge53 : q11EdgeS004G034082E2AtanSeries.hi = N3.frac (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651b358fe1478fee
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanH0) - (((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) / (13 : Rat))) = q11EdgeS004G034082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082E2AtanDown * q11EdgeS004G034082E2AtanH0) + (((-q11EdgeS004G034082E2AtanDown) * q11EdgeS004G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G034082E2AtanUp - q11EdgeS004G034082E2AtanDown)) = q11EdgeS004G034082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c700cd647f73285b : q11EdgeS004G034082E2AtanShifted.lo = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aae1118d48bd998d : q11EdgeS004G034082E2AtanShifted.hi = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanShifted_exact : atanS q11EdgeS004G034082E2AtanReduced = q11EdgeS004G034082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082E2AtanReduced q11EdgeS004G034082E2AtanRatio q11EdgeS004G034082E2AtanIndex q11EdgeS004G034082E2AtanSeries q11EdgeS004G034082E2AtanShifted
    q11EdgeS004G034082E2AtanIndex_exact q11EdgeS004G034082E2AtanRatio_exact q11EdgeS004G034082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082E2AtanSeries.lo = N3.frac (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d754188735998e52
  have hBridge9 : q11EdgeS004G034082E2AtanSeries.hi = N3.frac (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651b358fe1478fee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-402846509577621028624980463023030166628310302753273091232618483626683798754742746882790219405984813561621250978057112516663245120015721209463458548682284419397 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G034082E2AtanSeries.lo) = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-402846509557532576703612957655452936194611257754432560061457627704373512501506076988294399526381174789523048173061324497786041027995691206567849740079709468347 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G034082E2AtanSeries.hi) = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082E2AtanShifted.lo = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c700cd647f73285b
  have hBridge21 : q11EdgeS004G034082E2AtanShifted.hi = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae1118d48bd998d
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G034082E2AtanSeries.lo) = q11EdgeS004G034082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G034082E2AtanSeries.hi) = q11EdgeS004G034082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e183be825801c8a0 : q11EdgeS004G034082E2AtanPositive.lo = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56122856d5c92db8 : q11EdgeS004G034082E2AtanPositive.hi = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E2AtanPositive_exact : atanP q11EdgeS004G034082E2AtanMagnitude = q11EdgeS004G034082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082E2AtanMagnitude q11EdgeS004G034082E2AtanReduced q11EdgeS004G034082E2AtanShifted q11EdgeS004G034082E2AtanPositive
    q11EdgeS004G034082E2AtanReduced_exact q11EdgeS004G034082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E2AtanMagnitude = N3.frac (60717275109199259711) (263178893490000000000) := rfl
  have hInt5 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (60717275109199259711 : Int) * 1 ≤ (1 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202461618380800740289 rfl
  have hBridge8 : q11EdgeS004G034082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082E2AtanShifted.lo = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c700cd647f73285b
  have hBridge10 : q11EdgeS004G034082E2AtanShifted.hi = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae1118d48bd998d
  have hBridge11 : q11EdgeS004G034082E2AtanPositive.lo = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e183be825801c8a0
  have hBridge12 : q11EdgeS004G034082E2AtanPositive.hi = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56122856d5c92db8
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G034082E2AtanShifted.lo = q11EdgeS004G034082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G034082E2AtanShifted.hi = q11EdgeS004G034082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G034082E2AtanValue_exact : atanI q11EdgeS004G034082E2AtanArgument = q11EdgeS004G034082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082E2AtanArgument q11EdgeS004G034082E2AtanMagnitude q11EdgeS004G034082E2AtanPositive q11EdgeS004G034082E2AtanValue
    q11EdgeS004G034082E2AtanMagnitude_exact q11EdgeS004G034082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E2AtanArgument = N3.frac (-60717275109199259711) (263178893490000000000) := rfl
  have hInt5 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-60717275109199259711 : Int) * 1 < (0 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60717275109199259710 rfl
  have hBridge8 : q11EdgeS004G034082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082E2AtanPositive.lo = N3.frac (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e183be825801c8a0
  have hBridge10 : q11EdgeS004G034082E2AtanPositive.hi = N3.frac (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56122856d5c92db8
  have hBridge11 : (-q11EdgeS004G034082E2AtanPositive.hi) = N3.frac (-477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-249303252321 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1473379096224623177950603168977504349618689850486043072888596595009615923419848892590822878698022677978329874071429826053388412516339483575805802305018526867484779059458605056 rfl
  have hInt14 : (-477611198239893337019559580501936826279874050541729007339273094202081505262204066359917689395514674745545081149107316778506053584414800496025610036364790472327479482494268469 : Int) * 1099511627776 < ((-249303252321 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 633047759956544115402884400931055704832719306142669119143901400360246174566559183476561425713696647148265707164655079641042892070937766854011105198744929132515220940541394943 rfl
  have hBridge15 : (rdn (-q11EdgeS004G034082E2AtanPositive.hi)) = N3.frac (-249303252321) 1099511627776 := root129_rdn_cert (-249303252321 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G034082E2AtanPositive.lo) = N3.frac (-477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-249303252319 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1473379100865522858290056792735315723551188497082687599818995036907681200123673672190328998475952153709426661125121805746629719579544054085651188948278718097703551764705312767 rfl
  have hInt19 : (-477611198237977552949969729283663882406506018406630617091519028490227289968063246595365116166223945655092231370679024687121537263630783951267338933327838305390231836920335307 : Int) * 1099511627776 ≤ (-249303252319 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 633047755315644435063430777173244330900220659546024592213502958462180897862734403877055305935767171417168920110963099947801585007733196344165718555484737902296448235294687232 rfl
  have hBridge20 : (rup (-q11EdgeS004G034082E2AtanPositive.lo)) = N3.frac (-249303252319) 1099511627776 := root129_rup_cert (-249303252319 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G034082E2AtanValue.lo = N3.frac (-249303252321) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G034082E2AtanValue.hi = N3.frac (-249303252319) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-249303252321 : Int) * 1099511627776 = (-249303252321 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G034082E2AtanPositive.hi)) = q11EdgeS004G034082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-249303252319 : Int) * 1099511627776 = (-249303252319 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G034082E2AtanPositive.lo)) = q11EdgeS004G034082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G034082E2 : EV := ⟨⟨((521069387 : Rat) / 1099511627776), ((521069391 : Rat) / 1099511627776)⟩, ⟨((33248233447 : Rat) / 2199023255552), ((33248233449 : Rat) / 2199023255552)⟩, ⟨((-249303252321 : Rat) / 1099511627776), ((-249303252319 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082E2AtU_exact : edge q11EdgeS004G034082E2U q11EdgeS004G034082Y = q11EdgeS004G034082E2 := by
  refine q11Edge082_exact q11EdgeS004G034082E2U q11EdgeS004G034082Y q11EdgeS004G034082E2LogArgument q11EdgeS004G034082E2AtanArgument q11EdgeS004G034082E2LogValue q11EdgeS004G034082E2AtanValue q11EdgeS004G034082E2
    q11EdgeS004G034082E2LogArgument_exact q11EdgeS004G034082E2AtanArgument_exact q11EdgeS004G034082E2LogValue_exact q11EdgeS004G034082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E2U = N3.frac (-60717275109199259711) (266039101064644805000) := rfl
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
  have hInt16 : 0 < (266039101064644805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266039101064644804999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-60717275109199259711 : Int) * 1 < (0 : Int) * 266039101064644805000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60717275109199259710 rfl
  have hBridge19 : q11EdgeS004G034082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082E2LogValue.lo = N3.frac (33248233447) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082E2LogValue.hi = N3.frac (33248233449) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (33248233447 : Int) * (2199023255552 : Int) = (33248233447 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) = N3.frac (33248233447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (33248233449 : Int) * (2199023255552 : Int) = (33248233449 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) = N3.frac (33248233449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082E2AtanValue.lo = N3.frac (-249303252321) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082E2AtanValue.hi = N3.frac (-249303252319) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((33248233449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2165775022103 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2165775022103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-60717275109199259711 : Int) * (-2165775022103 : Int) * (585026170127302768297624207360000 : Int) = (131499957841659958439222262392233 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) - (1 : Rat))) = N3.frac (131499957841659958439222262392233) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (-249303252321 : Int) * (457051695411955287732518912 : Int) = (-102517740764529772328578125 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.lo) = N3.frac (-102517740764529772328578125) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((131499957841659958439222262392233 : Int) * 457051695411955287732518912 + (-102517740764529772328578125 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (277249663061849858642262392233 : Int) * 585026170127302768297624207360000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.lo)) = N3.frac (277249663061849858642262392233) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((33248233447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2165775022105 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2165775022105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (117005234025460553659524841472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-60717275109199259711 : Int) * (-2165775022105 : Int) * (117005234025460553659524841472000 : Int) = (26299991568356278597888132182331 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) - (1 : Rat))) = N3.frac (26299991568356278597888132182331) (117005234025460553659524841472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (-249303252319 : Int) * (457051695411955287732518912 : Int) = (-102517740763707338286421875 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.hi) = N3.frac (-102517740763707338286421875) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117005234025460553659524841472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (117005234025460553659524841472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((26299991568356278597888132182331 : Int) * 457051695411955287732518912 + (-102517740763707338286421875 : Int) * 117005234025460553659524841472000) * (117005234025460553659524841472000 : Int) = (55449932847199996564132182331 : Int) * 117005234025460553659524841472000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.hi)) = N3.frac (55449932847199996564132182331) (117005234025460553659524841472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (521069387 : Int) * 585026170127302768297624207360000 ≤ (277249663061849858642262392233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486290712801223344865977521143808 rfl
  have hInt80 : (277249663061849858642262392233 : Int) * 1099511627776 < ((521069387 : Int)+1) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98735457326079423431646686216191 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.lo))) = N3.frac (521069387) 1099511627776 := root129_rdn_cert (521069387 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117005234025460553659524841472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((521069391 : Int)-1) * 117005234025460553659524841472000 < (55449932847199996564132182331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4440783341619706135923293945855 rfl
  have hInt84 : (55449932847199996564132182331 : Int) * 1099511627776 ≤ (521069391 : Int) * 117005234025460553659524841472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112564450683840847523601547526144 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.hi))) = N3.frac (521069391) 1099511627776 := root129_rup_cert (521069391 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082E2.g.lo = N3.frac (521069387) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (521069387 : Int) * 1099511627776 = (521069387 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.lo))) = q11EdgeS004G034082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082E2.g.hi = N3.frac (521069391) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (521069391 : Int) * 1099511627776 = (521069391 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E2AtanValue.hi))) = q11EdgeS004G034082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082E2.l.lo = N3.frac (33248233447) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33248233447 : Int) * 2199023255552 = (33248233447 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.lo) = q11EdgeS004G034082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082E2.l.hi = N3.frac (33248233449) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (33248233449 : Int) * 2199023255552 = (33248233449 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E2LogValue.hi) = q11EdgeS004G034082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082E2.a.lo = N3.frac (-249303252321) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-249303252321 : Int) * 1099511627776 = (-249303252321 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082E2AtanValue.lo = q11EdgeS004G034082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082E2.a.hi = N3.frac (-249303252319) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-249303252319 : Int) * 1099511627776 = (-249303252319 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082E2AtanValue.hi = q11EdgeS004G034082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082E2_exact : edge (q11EdgeS004G034082X - 2) q11EdgeS004G034082Y = q11EdgeS004G034082E2 := by
  rw [q11EdgeS004G034082E2U_exact]
  exact q11EdgeS004G034082E2AtU_exact

end Li2Lean.P0.Q11Data
end
