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
def q11EdgeS004G034082E0U : Rat := ((471360927020090350289 : Rat) / 266039101064644805000)
def q11EdgeS004G034082E0LogArgument : Rat := ((291444253499859705652459137980734722383521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082E0AtanArgument : Rat := ((471360927020090350289 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082E0U_exact : q11EdgeS004G034082X = q11EdgeS004G034082E0U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082E0U = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471360927020090350289 : Int) * 266039101064644805000 = (471360927020090350289 : Int) * 266039101064644805000 := rfl
  have hBridge6 : q11EdgeS004G034082X = q11EdgeS004G034082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G034082E0LogArgument_exact : q11EdgeS004G034082E0U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082E0LogArgument := by
  have hBridge1 : q11EdgeS004G034082E0U = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471360927020090350289 : Int) * (471360927020090350289 : Int) * (70776803295284292617219560813488025000000 : Int) = (222181123521238941272359137980734722383521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082E0U * q11EdgeS004G034082E0U) = N3.frac (222181123521238941272359137980734722383521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0U ^ 2) = (q11EdgeS004G034082E0U * q11EdgeS004G034082E0U) := pow_two q11EdgeS004G034082E0U
  have hBridge8 : (q11EdgeS004G034082E0U ^ 2) = N3.frac (222181123521238941272359137980734722383521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((222181123521238941272359137980734722383521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (291444253499859705652459137980734722383521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082E0U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (291444253499859705652459137980734722383521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082E0LogArgument = N3.frac (291444253499859705652459137980734722383521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291444253499859705652459137980734722383521 : Int) * 70776803295284292617219560813488025000000 = (291444253499859705652459137980734722383521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082E0U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082E0AtanArgument_exact : q11EdgeS004G034082E0U / q11EdgeS004G034082Y = q11EdgeS004G034082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G034082E0U = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (471360927020090350289 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (471360927020090350289 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082E0U / q11EdgeS004G034082Y) = N3.frac (471360927020090350289) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082E0AtanArgument = N3.frac (471360927020090350289) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (471360927020090350289 : Int) * 263178893490000000000 = (471360927020090350289 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082E0U / q11EdgeS004G034082Y) = q11EdgeS004G034082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082E0LogK : Int := 2
def q11EdgeS004G034082E0LogDown : Rat := ((1131890431087 : Rat) / 1099511627776)
def q11EdgeS004G034082E0LogUp : Rat := ((70743151943 : Rat) / 68719476736)
def q11EdgeS004G034082E0LogY : Rat := ((32378803311 : Rat) / 2231402058863)
theorem q11EdgeS004G034082E0LogK_exact : logRed q11EdgeS004G034082E0LogArgument = q11EdgeS004G034082E0LogK := by
  have hBridge1 : q11EdgeS004G034082E0LogArgument = N3.frac (291444253499859705652459137980734722383521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27537085153674659217024704391304852958881 : Int) * 291444253499859705652459137980734722383521 + (-113392027507824787012455244789477254733029 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082E0LogArgument.num = (291444253499859705652459137980734722383521 : Int) ∧ q11EdgeS004G034082E0LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (27537085153674659217024704391304852958881) (-113392027507824787012455244789477254733029) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 291444253499859705652459137980734722383521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (291444253499859705652459137980734722383521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 291444253499859705652459137980734722383521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283107213181137170468878243253952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291444253499859705652459137980734722383521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (291444253499859705652459137980734722383521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082E0LogArgument / pow2z (2 : Int)) = N3.frac (291444253499859705652459137980734722383521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (283107213181137170468878243253952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283107213181137170468878243253952099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (291444253499859705652459137980734722383521 : Int) * 3 ≤ (4 : Int) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258096092224969564918135559073604232849437 rfl
  have hBridge42 : (q11EdgeS004G034082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (283107213181137170468878243253952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283107213181137170468878243253952099999999 rfl
  have hInt45 : (2 : Int) * 283107213181137170468878243253952100000000 ≤ (291444253499859705652459137980734722383521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308118334137304776019620927434299967150563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G034082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 291444253499859705652459137980734722383521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G034082E0LogDown_exact : rdn (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK) = q11EdgeS004G034082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G034082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogArgument = N3.frac (291444253499859705652459137980734722383521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283107213181137170468878243253952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291444253499859705652459137980734722383521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (291444253499859705652459137980734722383521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK) = N3.frac (291444253499859705652459137980734722383521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (283107213181137170468878243253952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131890431087 : Int) * 283107213181137170468878243253952100000000 ≤ (291444253499859705652459137980734722383521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155369450669574264492328250899704568279296 rfl
  have hInt18 : (291444253499859705652459137980734722383521 : Int) * 1099511627776 < ((1131890431087 : Int)+1) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127737762511562905976549992354247531720703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK)) = N3.frac (1131890431087) 1099511627776 := root129_rdn_cert (1131890431087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082E0LogDown = N3.frac (1131890431087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131890431087 : Int) * 1099511627776 = (1131890431087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK)) = q11EdgeS004G034082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082E0LogUp_exact : rup (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK) = q11EdgeS004G034082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G034082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogArgument = N3.frac (291444253499859705652459137980734722383521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283107213181137170468878243253952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291444253499859705652459137980734722383521 : Int) * 1 * (283107213181137170468878243253952100000000 : Int) = (291444253499859705652459137980734722383521 : Int) * 70776803295284292617219560813488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK) = N3.frac (291444253499859705652459137980734722383521) (283107213181137170468878243253952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (283107213181137170468878243253952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131890431088 : Int)-1) * 283107213181137170468878243253952100000000 < (291444253499859705652459137980734722383521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155369450669574264492328250899704568279295 rfl
  have hInt18 : (291444253499859705652459137980734722383521 : Int) * 1099511627776 ≤ (1131890431088 : Int) * 283107213181137170468878243253952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127737762511562905976549992354247531720704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK)) = N3.frac (1131890431088) 1099511627776 := root129_rup_cert (1131890431088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082E0LogUp = N3.frac (70743151943) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131890431088 : Int) * 68719476736 = (70743151943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082E0LogArgument / pow2z q11EdgeS004G034082E0LogK)) = q11EdgeS004G034082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082E0LogY_exact : logCoordinate q11EdgeS004G034082E0LogDown = q11EdgeS004G034082E0LogY := by
  have hBridge1 : q11EdgeS004G034082E0LogDown = N3.frac (1131890431087) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131890431087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32378803311 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082E0LogDown - (1 : Rat)) = N3.frac (32378803311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131890431087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231402058863 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082E0LogDown + (1 : Rat)) = N3.frac (2231402058863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32378803311 : Int) * 1099511627776 * (2231402058863 : Int) = (32378803311 : Int) * 1099511627776 * (2231402058863 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082E0LogDown - (1 : Rat)) / (q11EdgeS004G034082E0LogDown + (1 : Rat))) = N3.frac (32378803311) (2231402058863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082E0LogDown = ((q11EdgeS004G034082E0LogDown - (1 : Rat)) / (q11EdgeS004G034082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082E0LogDown = N3.frac (32378803311) (2231402058863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt23 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32378803311 : Int) * 2231402058863 = (32378803311 : Int) * 2231402058863 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082E0LogDown = q11EdgeS004G034082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082E0LogH0 : Rat := ((1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748 : Rat) / 1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865)
def q11EdgeS004G034082E0LogH1 : Rat := ((236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969 : Rat) / 709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755)
def q11EdgeS004G034082E0LogH2 : Rat := ((9506551912358437087167764323593777109646391055727273443268768972878189955168 : Rat) / 47525610702854231059251623236939460546620114791721934752068413222335846954465)
def q11EdgeS004G034082E0LogH3 : Rat := ((272756514286282257255694559766008255711623754539255 : Rat) / 1908982921293357915272604021215388889840056168486797)
def q11EdgeS004G034082E0LogH4 : Rat := ((54780142113413060306444948 : Rat) / 492936359681505496368424131)
def q11EdgeS004G034082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082E0LogP1 : Rat := ((1048386903852424562721 : Rat) / 4979155148298035316852769)
def q11EdgeS004G034082E0LogP2 : Rat := ((1099115100169272904431024521256088062923841 : Rat) / 24791985990822830068475376898901154413507222967361)
def q11EdgeS004G034082E0LogP3 : Rat := ((1152297876843911504680097343596857535021744027551346097150731361 : Rat) / 123443144682738262491562657758284313108104194264212817537840034343729472609)
def q11EdgeS004G034082E0LogP4 : Rat := ((1208054003420110810590645235740189474780925232303946504185241948982407147425766193281 : Rat) / 614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321)
def q11EdgeS004G034082E0LogP5 : Rat := ((1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601 : Rat) / 3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849)
def q11EdgeS004G034082E0LogP6 : Rat := ((1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321 : Rat) / 15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881)
theorem q11EdgeS004G034082E0LogH6_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 6 0 = q11EdgeS004G034082E0LogH6 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082E0LogH5_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 5 1 = q11EdgeS004G034082E0LogH5 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048386903852424562721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4979155148298035316852769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH6)) = q11EdgeS004G034082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 5 0 q11EdgeS004G034082E0LogH6 q11EdgeS004G034082E0LogH5 q11EdgeS004G034082E0LogH6_exact hBridge32
theorem q11EdgeS004G034082E0LogH4_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 4 2 = q11EdgeS004G034082E0LogH4 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH4 = N3.frac (54780142113413060306444948) (492936359681505496368424131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54770706631278388485380459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048386903852424562721 : Int) * (1 : Int) * (54770706631278388485380459 : Int) = (1048386903852424562721 : Int) * 4979155148298035316852769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH5) = N3.frac (1048386903852424562721) (54770706631278388485380459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54770706631278388485380459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492936359681505496368424131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54770706631278388485380459 + (1048386903852424562721 : Int) * 9) * (492936359681505496368424131 : Int) = (54780142113413060306444948 : Int) * 9 * 54770706631278388485380459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH5)) = N3.frac (54780142113413060306444948) (492936359681505496368424131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492936359681505496368424131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492936359681505496368424131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54780142113413060306444948 : Int) * 492936359681505496368424131 = (54780142113413060306444948 : Int) * 492936359681505496368424131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH5)) = q11EdgeS004G034082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 4 1 q11EdgeS004G034082E0LogH5 q11EdgeS004G034082E0LogH4 q11EdgeS004G034082E0LogH5_exact hBridge32
theorem q11EdgeS004G034082E0LogH3_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 3 3 = q11EdgeS004G034082E0LogH3 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH3 = N3.frac (272756514286282257255694559766008255711623754539255) (1908982921293357915272604021215388889840056168486797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E0LogH4 = N3.frac (54780142113413060306444948) (492936359681505496368424131) := rfl
  have hInt19 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492936359681505496368424131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272711845899051130753229145887912698548579452640971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048386903852424562721 : Int) * (54780142113413060306444948 : Int) * (272711845899051130753229145887912698548579452640971 : Int) = (6381198175875214637916268299365309006328842612 : Int) * 4979155148298035316852769 * 492936359681505496368424131 := rfl
  have hBridge23 : ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH4) = N3.frac (6381198175875214637916268299365309006328842612) (272711845899051130753229145887912698548579452640971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272711845899051130753229145887912698548579452640971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1908982921293357915272604021215388889840056168486797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272711845899051130753229145887912698548579452640971 + (6381198175875214637916268299365309006328842612 : Int) * 7) * (1908982921293357915272604021215388889840056168486797 : Int) = (272756514286282257255694559766008255711623754539255 : Int) * 7 * 272711845899051130753229145887912698548579452640971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH4)) = N3.frac (272756514286282257255694559766008255711623754539255) (1908982921293357915272604021215388889840056168486797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1908982921293357915272604021215388889840056168486797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1908982921293357915272604021215388889840056168486797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272756514286282257255694559766008255711623754539255 : Int) * 1908982921293357915272604021215388889840056168486797 = (272756514286282257255694559766008255711623754539255 : Int) * 1908982921293357915272604021215388889840056168486797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH4)) = q11EdgeS004G034082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 3 2 q11EdgeS004G034082E0LogH4 q11EdgeS004G034082E0LogH3 q11EdgeS004G034082E0LogH4_exact hBridge32
theorem q11EdgeS004G034082E0LogH2_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 2 4 = q11EdgeS004G034082E0LogH2 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH2 = N3.frac (9506551912358437087167764323593777109646391055727273443268768972878189955168) (47525610702854231059251623236939460546620114791721934752068413222335846954465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E0LogH3 = N3.frac (272756514286282257255694559766008255711623754539255) (1908982921293357915272604021215388889840056168486797) := rfl
  have hInt19 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1908982921293357915272604021215388889840056168486797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9505122140570846211850324647387892109324022958344386950413682644467169390893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048386903852424562721 : Int) * (272756514286282257255694559766008255711623754539255 : Int) * (9505122140570846211850324647387892109324022958344386950413682644467169390893 : Int) = (285954357518175063487935241177000064473619476577298571017265682204112855 : Int) * 4979155148298035316852769 * 1908982921293357915272604021215388889840056168486797 := rfl
  have hBridge23 : ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH3) = N3.frac (285954357518175063487935241177000064473619476577298571017265682204112855) (9505122140570846211850324647387892109324022958344386950413682644467169390893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9505122140570846211850324647387892109324022958344386950413682644467169390893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47525610702854231059251623236939460546620114791721934752068413222335846954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9505122140570846211850324647387892109324022958344386950413682644467169390893 + (285954357518175063487935241177000064473619476577298571017265682204112855 : Int) * 5) * (47525610702854231059251623236939460546620114791721934752068413222335846954465 : Int) = (9506551912358437087167764323593777109646391055727273443268768972878189955168 : Int) * 5 * 9505122140570846211850324647387892109324022958344386950413682644467169390893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH3)) = N3.frac (9506551912358437087167764323593777109646391055727273443268768972878189955168) (47525610702854231059251623236939460546620114791721934752068413222335846954465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47525610702854231059251623236939460546620114791721934752068413222335846954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47525610702854231059251623236939460546620114791721934752068413222335846954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9506551912358437087167764323593777109646391055727273443268768972878189955168 : Int) * 47525610702854231059251623236939460546620114791721934752068413222335846954465 = (9506551912358437087167764323593777109646391055727273443268768972878189955168 : Int) * 47525610702854231059251623236939460546620114791721934752068413222335846954465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH3)) = q11EdgeS004G034082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 2 3 q11EdgeS004G034082E0LogH3 q11EdgeS004G034082E0LogH2 q11EdgeS004G034082E0LogH3_exact hBridge32
theorem q11EdgeS004G034082E0LogH1_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 1 5 = q11EdgeS004G034082E0LogH1 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH1 = N3.frac (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969) (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E0LogH2 = N3.frac (9506551912358437087167764323593777109646391055727273443268768972878189955168) (47525610702854231059251623236939460546620114791721934752068413222335846954465) := rfl
  have hInt19 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47525610702854231059251623236939460546620114791721934752068413222335846954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236637389207124853316700723236706910766147581058576304680069353022970814713188597416219731757452163585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048386903852424562721 : Int) * (9506551912358437087167764323593777109646391055727273443268768972878189955168 : Int) * (236637389207124853316700723236706910766147581058576304680069353022970814713188597416219731757452163585 : Int) = (9966544525709807640612780530490340277961081139967880784436777507610232955925951746036056994092128 : Int) * 4979155148298035316852769 * 47525610702854231059251623236939460546620114791721934752068413222335846954465 := rfl
  have hBridge23 : ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH2) = N3.frac (9966544525709807640612780530490340277961081139967880784436777507610232955925951746036056994092128) (236637389207124853316700723236706910766147581058576304680069353022970814713188597416219731757452163585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236637389207124853316700723236706910766147581058576304680069353022970814713188597416219731757452163585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 236637389207124853316700723236706910766147581058576304680069353022970814713188597416219731757452163585 + (9966544525709807640612780530490340277961081139967880784436777507610232955925951746036056994092128 : Int) * 3) * (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 : Int) = (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969 : Int) * 3 * 236637389207124853316700723236706910766147581058576304680069353022970814713188597416219731757452163585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH2)) = N3.frac (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969) (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969 : Int) * 709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 = (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969 : Int) * 709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH2)) = q11EdgeS004G034082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 1 4 q11EdgeS004G034082E0LogH2 q11EdgeS004G034082E0LogH1 q11EdgeS004G034082E0LogH2_exact hBridge32
theorem q11EdgeS004G034082E0LogH0_exact : hsum (q11EdgeS004G034082E0LogY ^ 2) 0 6 = q11EdgeS004G034082E0LogH0 := by
  have hBridge1 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt2 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge6 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge8 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082E0LogH0 = N3.frac (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748) (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082E0LogH1 = N3.frac (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969) (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755) := rfl
  have hInt19 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048386903852424562721 : Int) * (236667288840701982739622561578298381786981464301996208322422663355493645412056375271457839928434439969 : Int) * (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) = (82706295396950340743584114461833161381843998925334815613016303619639576913290934465238617549937950343607422477230449931883 : Int) * 4979155148298035316852769 * 709912167621374559950102169710120732298442743175728914040208059068912444139565792248659195272356490755 := rfl
  have hBridge23 : ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH1) = N3.frac (82706295396950340743584114461833161381843998925334815613016303619639576913290934465238617549937950343607422477230449931883) (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 + (82706295396950340743584114461833161381843998925334815613016303619639576913290934465238617549937950343607422477230449931883 : Int) * 1) * (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) = (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748 : Int) * 1 * 1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH1)) = N3.frac (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748) (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748 : Int) * 1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 = (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748 : Int) * 1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082E0LogY ^ 2) * q11EdgeS004G034082E0LogH1)) = q11EdgeS004G034082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 0 5 q11EdgeS004G034082E0LogH1 q11EdgeS004G034082E0LogH0 q11EdgeS004G034082E0LogH1_exact hBridge32
theorem q11EdgeS004G034082E0LogP0_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082E0LogP0 := by
  have hBridge1 : q11EdgeS004G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082E0LogP1_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082E0LogP1 := by
  have hBridge1 : q11EdgeS004G034082E0LogP1 = N3.frac (1048386903852424562721) (4979155148298035316852769) := rfl
  have hBridge2 : q11EdgeS004G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt4 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge8 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge10 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1048386903852424562721 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 1 * 4979155148298035316852769 := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogP0 * (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1048386903852424562721 : Int) * 4979155148298035316852769 = (1048386903852424562721 : Int) * 4979155148298035316852769 := rfl
  have hBridge19 : (q11EdgeS004G034082E0LogP0 * (q11EdgeS004G034082E0LogY ^ 2)) = q11EdgeS004G034082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 0 q11EdgeS004G034082E0LogP0 q11EdgeS004G034082E0LogP1 q11EdgeS004G034082E0LogP0_exact hBridge19
theorem q11EdgeS004G034082E0LogP2_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082E0LogP2 := by
  have hBridge1 : q11EdgeS004G034082E0LogP2 = N3.frac (1099115100169272904431024521256088062923841) (24791985990822830068475376898901154413507222967361) := rfl
  have hBridge2 : q11EdgeS004G034082E0LogP1 = N3.frac (1048386903852424562721) (4979155148298035316852769) := rfl
  have hBridge3 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt4 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge8 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge10 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge9.trans hBridge8
  have hInt11 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24791985990822830068475376898901154413507222967361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1048386903852424562721 : Int) * (1048386903852424562721 : Int) * (24791985990822830068475376898901154413507222967361 : Int) = (1099115100169272904431024521256088062923841 : Int) * 4979155148298035316852769 * 4979155148298035316852769 := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogP1 * (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (1099115100169272904431024521256088062923841) (24791985990822830068475376898901154413507222967361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24791985990822830068475376898901154413507222967361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24791985990822830068475376898901154413507222967361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099115100169272904431024521256088062923841 : Int) * 24791985990822830068475376898901154413507222967361 = (1099115100169272904431024521256088062923841 : Int) * 24791985990822830068475376898901154413507222967361 := rfl
  have hBridge19 : (q11EdgeS004G034082E0LogP1 * (q11EdgeS004G034082E0LogY ^ 2)) = q11EdgeS004G034082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 1 q11EdgeS004G034082E0LogP1 q11EdgeS004G034082E0LogP2 q11EdgeS004G034082E0LogP1_exact hBridge19
theorem q11EdgeS004G034082E0LogP3_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082E0LogP3 := by
  have hBridge1 : q11EdgeS004G034082E0LogP3 = N3.frac (1152297876843911504680097343596857535021744027551346097150731361) (123443144682738262491562657758284313108104194264212817537840034343729472609) := rfl
  have hBridge2 : q11EdgeS004G034082E0LogP2 = N3.frac (1099115100169272904431024521256088062923841) (24791985990822830068475376898901154413507222967361) := rfl
  have hBridge3 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt4 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge8 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge10 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge9.trans hBridge8
  have hInt11 : (24791985990822830068475376898901154413507222967361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123443144682738262491562657758284313108104194264212817537840034343729472609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099115100169272904431024521256088062923841 : Int) * (1048386903852424562721 : Int) * (123443144682738262491562657758284313108104194264212817537840034343729472609 : Int) = (1152297876843911504680097343596857535021744027551346097150731361 : Int) * 24791985990822830068475376898901154413507222967361 * 4979155148298035316852769 := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogP2 * (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (1152297876843911504680097343596857535021744027551346097150731361) (123443144682738262491562657758284313108104194264212817537840034343729472609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123443144682738262491562657758284313108104194264212817537840034343729472609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123443144682738262491562657758284313108104194264212817537840034343729472609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1152297876843911504680097343596857535021744027551346097150731361 : Int) * 123443144682738262491562657758284313108104194264212817537840034343729472609 = (1152297876843911504680097343596857535021744027551346097150731361 : Int) * 123443144682738262491562657758284313108104194264212817537840034343729472609 := rfl
  have hBridge19 : (q11EdgeS004G034082E0LogP2 * (q11EdgeS004G034082E0LogY ^ 2)) = q11EdgeS004G034082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 2 q11EdgeS004G034082E0LogP2 q11EdgeS004G034082E0LogP3 q11EdgeS004G034082E0LogP2_exact hBridge19
theorem q11EdgeS004G034082E0LogP4_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082E0LogP4 := by
  have hBridge1 : q11EdgeS004G034082E0LogP4 = N3.frac (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281) (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321) := rfl
  have hBridge2 : q11EdgeS004G034082E0LogP3 = N3.frac (1152297876843911504680097343596857535021744027551346097150731361) (123443144682738262491562657758284313108104194264212817537840034343729472609) := rfl
  have hBridge3 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt4 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge8 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge10 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge9.trans hBridge8
  have hInt11 : (123443144682738262491562657758284313108104194264212817537840034343729472609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1152297876843911504680097343596857535021744027551346097150731361 : Int) * (1048386903852424562721 : Int) * (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 : Int) = (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281 : Int) * 123443144682738262491562657758284313108104194264212817537840034343729472609 * 4979155148298035316852769 := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogP3 * (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281) (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281 : Int) * 614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 = (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281 : Int) * 614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 := rfl
  have hBridge19 : (q11EdgeS004G034082E0LogP3 * (q11EdgeS004G034082E0LogY ^ 2)) = q11EdgeS004G034082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 3 q11EdgeS004G034082E0LogP3 q11EdgeS004G034082E0LogP4 q11EdgeS004G034082E0LogP3_exact hBridge19
theorem q11EdgeS004G034082E0LogP5_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082E0LogP5 := by
  have hBridge1 : q11EdgeS004G034082E0LogP5 = N3.frac (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601) (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849) := rfl
  have hBridge2 : q11EdgeS004G034082E0LogP4 = N3.frac (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281) (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321) := rfl
  have hBridge3 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt4 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge8 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge10 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge9.trans hBridge8
  have hInt11 : (614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1208054003420110810590645235740189474780925232303946504185241948982407147425766193281 : Int) * (1048386903852424562721 : Int) * (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 : Int) = (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601 : Int) * 614642569369155463160261618796641326665318392359938453714465852007716401852437915366804498071304321 * 4979155148298035316852769 := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogP4 * (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601) (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601 : Int) * 3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 = (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601 : Int) * 3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 := rfl
  have hBridge19 : (q11EdgeS004G034082E0LogP4 * (q11EdgeS004G034082E0LogY ^ 2)) = q11EdgeS004G034082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 4 q11EdgeS004G034082E0LogP4 q11EdgeS004G034082E0LogP5 q11EdgeS004G034082E0LogP4_exact hBridge19
theorem q11EdgeS004G034082E0LogP6_exact : (q11EdgeS004G034082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082E0LogP6 := by
  have hBridge1 : q11EdgeS004G034082E0LogP6 = N3.frac (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321) (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881) := rfl
  have hBridge2 : q11EdgeS004G034082E0LogP5 = N3.frac (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601) (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849) := rfl
  have hBridge3 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hInt4 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge8 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge10 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge9.trans hBridge8
  have hInt11 : (3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266507996332136286240687555644457776907843781575506878618929287392031295517677645342360726858941193277601 : Int) * (1048386903852424562721 : Int) * (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 : Int) = (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321 : Int) * 3060400713637562729719877286612570492139611424309021841582205512022161817217563305064255552649319444124131586857168550514849 * 4979155148298035316852769 := rfl
  have hBridge15 : (q11EdgeS004G034082E0LogP5 * (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321) (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321 : Int) * 15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 = (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321 : Int) * 15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 := rfl
  have hBridge19 : (q11EdgeS004G034082E0LogP5 * (q11EdgeS004G034082E0LogY ^ 2)) = q11EdgeS004G034082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0LogY ^ 2) 5 q11EdgeS004G034082E0LogP5 q11EdgeS004G034082E0LogP6 q11EdgeS004G034082E0LogP5_exact hBridge19
def q11EdgeS004G034082E0LogPositive : QI := ⟨((778078989719 : Rat) / 549755813888), ((97259873715 : Rat) / 68719476736)⟩
theorem q11EdgeS004G034082E0LogPositive_exact : logPos q11EdgeS004G034082E0LogArgument q11EdgeS004G034082E0LogK = q11EdgeS004G034082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082E0LogArgument q11EdgeS004G034082E0LogK q11EdgeS004G034082E0LogDown q11EdgeS004G034082E0LogUp q11EdgeS004G034082E0LogY q11EdgeS004G034082E0LogH0 q11EdgeS004G034082E0LogP6 q11EdgeS004G034082E0LogPositive
    q11EdgeS004G034082E0LogDown_exact q11EdgeS004G034082E0LogUp_exact q11EdgeS004G034082E0LogY_exact q11EdgeS004G034082E0LogH0_exact q11EdgeS004G034082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E0LogDown = N3.frac (1131890431087) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082E0LogUp = N3.frac (70743151943) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G034082E0LogY = N3.frac (32378803311) (2231402058863) := rfl
  have hBridge7 : q11EdgeS004G034082E0LogH0 = N3.frac (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748) (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865) := rfl
  have hBridge8 : q11EdgeS004G034082E0LogP6 = N3.frac (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321) (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131890431087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131890431086 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231402058863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231402058862 rfl
  have hInt15 : (0 : Int) * 2231402058863 ≤ (32378803311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32378803311 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32378803311 : Int) * (1178336981045858601282896339460301472635132242357898743824762138432151939205675163384203626387537923938134268362487122398148748 : Int) * (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) = (38153141343361390722056472843786989275216595743780786293555949131654401558007785690174918343175019900746128007617860586900040942012904628 : Int) * 2231402058863 * 1178254274750461650942152755345839639473750398358973409009149122128532299628761872449738387769987985987790660940009891948216865 := rfl
  have hBridge21 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0) = N3.frac (38153141343361390722056472843786989275216595743780786293555949131654401558007785690174918343175019900746128007617860586900040942012904628) (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (38153141343361390722056472843786989275216595743780786293555949131654401558007785690174918343175019900746128007617860586900040942012904628 : Int) * (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) = (76306282686722781444112945687573978550433191487561572587111898263308803116015571380349836686350039801492256015235721173800081884025809256 : Int) * 1 * 2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) = N3.frac (76306282686722781444112945687573978550433191487561572587111898263308803116015571380349836686350039801492256015235721173800081884025809256) (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34002573098578018017429386467864447224987950875698952233461170792062962086790964497194595055790854119063898183953391762913153478722572914703265051063996374416303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32378803311 : Int) * (1327790396978986245461867084731228236425292534401570624154976680235597058985228263934413431296873040410005198188415977188912321 : Int) * (34002573098578018017429386467864447224987950875698952233461170792062962086790964497194595055790854119063898183953391762913153478722572914703265051063996374416303 : Int) = (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * 2231402058863 * 15238209969163451768243070963355128797507129808092298178331032741282557708864547974905780136843077994942102842820967322760557693803207752061281266881 := rfl
  have hBridge31 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) = N3.frac (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831) (34002573098578018017429386467864447224987950875698952233461170792062962086790964497194595055790854119063898183953391762913153478722572914703265051063996374416303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231402058863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32378803311 : Int) * (32378803311 : Int) * (4979155148298035316852769 : Int) = (1048386903852424562721 : Int) * 2231402058863 * 2231402058863 := rfl
  have hBridge36 : (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) = N3.frac (1048386903852424562721) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082E0LogY ^ 2) = (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogY) := pow_two q11EdgeS004G034082E0LogY
  have hBridge38 : (q11EdgeS004G034082E0LogY ^ 2) = N3.frac (1048386903852424562721) (4979155148298035316852769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4979155148298035316852769 - (1048386903852424562721 : Int) * 1) * (4979155148298035316852769 : Int) = (4978106761394182892290048 : Int) * 1 * 4979155148298035316852769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2)) = N3.frac (4978106761394182892290048) (4979155148298035316852769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34002573098578018017429386467864447224987950875698952233461170792062962086790964497194595055790854119063898183953391762913153478722572914703265051063996374416303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4979155148298035316852769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33995413680710507095043183649740620052319502108046475132437188435915740220676088427280863868333178035091023149213087855655757400533502449011237981050038413950976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4978106761394182892290048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * 4979155148298035316852769 * (33995413680710507095043183649740620052319502108046475132437188435915740220676088427280863868333178035091023149213087855655757400533502449011237981050038413950976 : Int) = (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * 34002573098578018017429386467864447224987950875698952233461170792062962086790964497194595055790854119063898183953391762913153478722572914703265051063996374416303 * (4978106761394182892290048 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))) = N3.frac (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831) (33995413680710507095043183649740620052319502108046475132437188435915740220676088427280863868333178035091023149213087855655757400533502449011237981050038413950976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33995413680710507095043183649740620052319502108046475132437188435915740220676088427280863868333178035091023149213087855655757400533502449011237981050038413950976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * (16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 : Int) = (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * 1 * 33995413680710507095043183649740620052319502108046475132437188435915740220676088427280863868333178035091023149213087855655757400533502449011237981050038413950976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2)))) = N3.frac (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831) (16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G034082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G034082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G034082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((70743151943 : Int) * 1099511627776 - (1131890431087 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G034082E0LogUp - q11EdgeS004G034082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131890431087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131890431087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131890431087 : Int) = (1 : Int) * 1099511627776 * (1131890431087 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082E0LogUp - q11EdgeS004G034082E0LogDown) / q11EdgeS004G034082E0LogDown) = N3.frac (1) (1131890431087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((76306282686722781444112945687573978550433191487561572587111898263308803116015571380349836686350039801492256015235721173800081884025809256 : Int) * 16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 - (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * 2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495) * (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) = (189930410889815277224492647602111104840191516609526921348832259999784775321534567363529933908498182179537518710042815705446603064415047495484264913662484992032209 : Int) * 2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 * 16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) = N3.frac (189930410889815277224492647602111104840191516609526921348832259999784775321534567363529933908498182179537518710042815705446603064415047495484264913662484992032209) (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((189930410889815277224492647602111104840191516609526921348832259999784775321534567363529933908498182179537518710042815705446603064415047495484264913662484992032209 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880) * (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 : Int) = (883293446695318736410460797933689023415801254329787908217093294653772073271098954031027842003081806686222970353859064770724735547759718104576938569000500752114979528357519772417 : Int) * 6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogK : Rat) * L2.lo)) = N3.frac (883293446695318736410460797933689023415801254329787908217093294653772073271098954031027842003081806686222970353859064770724735547759718104576938569000500752114979528357519772417) (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((76306282686722781444112945687573978550433191487561572587111898263308803116015571380349836686350039801492256015235721173800081884025809256 : Int) * 16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 + (42992264102017204241984160687337410366663952717025156328989495511140138313532771212370367496118063824774113108630294444049654731683494831 : Int) * 2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495) * (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) = (189930410889815277224525751645469658087457844413256171154814591243376884691907889275073511814999602413371043893014826614591679131508692822206183147805881283052079 : Int) * 2629159014542311003472045701992154901123164284742379681414085143921396006308015252755901235955677451213930875602181627824837278742619324495 * 16997706840355253547521591824870310026159751054023237566218594217957870110338044213640431934166589017545511574606543927827878700266751224505618990525019206975488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) = N3.frac (189930410889815277224525751645469658087457844413256171154814591243376884691907889275073511814999602413371043893014826614591679131508692822206183147805881283052079) (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131890431087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((189930410889815277224525751645469658087457844413256171154814591243376884691907889275073511814999602413371043893014826614591679131508692822206183147805881283052079 : Int) * 1131890431087 + (1 : Int) * 6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880) * (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) = (189930410895596859040048472499574428002477962095887904541568512532023742792081635984453574644186556489242078239760922543073478503161669323311430379848703281398319 : Int) * 6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 * 1131890431087 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogUp - q11EdgeS004G034082E0LogDown) / q11EdgeS004G034082E0LogDown)) = N3.frac (189930410895596859040048472499574428002477962095887904541568512532023742792081635984453574644186556489242078239760922543073478503161669323311430379848703281398319) (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((189930410895596859040048472499574428002477962095887904541568512532023742792081635984453574644186556489242078239760922543073478503161669323311430379848703281398319 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880) * (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 : Int) = (883293446695870111020278689928598011261591933421385572278914208049065963308305163802065058258331656802400309156103859652653839337203083263826686042277746915696392475316468364543 : Int) * 6544117133536772615795812852575069360071504155798946462994158773913779992480147022251566294654136771755021956223519412213733299602699221434663311352132394685562880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogUp - q11EdgeS004G034082E0LogDown) / q11EdgeS004G034082E0LogDown)) + ((q11EdgeS004G034082E0LogK : Rat) * L2.hi)) = N3.frac (883293446695870111020278689928598011261591933421385572278914208049065963308305163802065058258331656802400309156103859652653839337203083263826686042277746915696392475316468364543) (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556157979438 : Int) * 624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 ≤ (883293446695318736410460797933689023415801254329787908217093294653772073271098954031027842003081806686222970353859064770724735547759718104576938569000500752114979528357519772417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301946966698829583336811141286348020846291644564783937862340666918290161589934994307616532186798548944272823434007314293409598770544044786613970911282094593293316660320735854592 rfl
  have hInt114 : (883293446695318736410460797933689023415801254329787908217093294653772073271098954031027842003081806686222970353859064770724735547759718104576938569000500752114979528357519772417 : Int) * 1099511627776 < ((1556157979438 : Int)+1) * 624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322148676681981403734780508014710687351445491875392688628648901211609816330611253389409367190465166013443351285185134533736292381141595685289192173905092094706683339679264145407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogK : Rat) * L2.lo))) = N3.frac (1556157979438) 1099511627776 := root129_rdn_cert (1556157979438 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556157979440 : Int)-1) * 624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 < (883293446695870111020278689928598011261591933421385572278914208049065963308305163802065058258331656802400309156103859652653839337203083263826686042277746915696392475316468364543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284094118073245894516560623283198550419551125216535693230059071504139092397834651296080439627703331126577232167917500025988098828713711574718798488145427114168032238282492346367 rfl
  have hInt118 : (883293446695870111020278689928598011261591933421385572278914208049065963308305163802065058258331656802400309156103859652653839337203083263826686042277746915696392475316468364543 : Int) * 1099511627776 ≤ (1556157979440 : Int) * 624095643380810987071591649301058708197737136440176626490989568129899977920546247697025899377263714957716174719192448827145891151685640471903163085187186688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340001525307565092555031026017860157778186011223640933260930496625760885522711596400945459749560383831138942551274948801157792322971928897184364597041759573831967761717507653632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogUp - q11EdgeS004G034082E0LogDown) / q11EdgeS004G034082E0LogDown)) + ((q11EdgeS004G034082E0LogK : Rat) * L2.hi))) = N3.frac (1556157979440) 1099511627776 := root129_rup_cert (1556157979440 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082E0LogPositive.lo = N3.frac (778078989719) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G034082E0LogPositive.hi = N3.frac (97259873715) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556157979438 : Int) * 549755813888 = (778078989719 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogK : Rat) * L2.lo))) = q11EdgeS004G034082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556157979440 : Int) * 68719476736 = (97259873715 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082E0LogY * q11EdgeS004G034082E0LogP6) / ((1 : Rat) - (q11EdgeS004G034082E0LogY ^ 2))))) + ((q11EdgeS004G034082E0LogUp - q11EdgeS004G034082E0LogDown) / q11EdgeS004G034082E0LogDown)) + ((q11EdgeS004G034082E0LogK : Rat) * L2.hi))) = q11EdgeS004G034082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082E0LogValue : QI := ⟨((778078989719 : Rat) / 549755813888), ((97259873715 : Rat) / 68719476736)⟩
theorem q11EdgeS004G034082E0LogValue_exact : logI q11EdgeS004G034082E0LogArgument = q11EdgeS004G034082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082E0LogArgument q11EdgeS004G034082E0LogK q11EdgeS004G034082E0LogPositive q11EdgeS004G034082E0LogValue q11EdgeS004G034082E0LogK_exact q11EdgeS004G034082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E0LogArgument = N3.frac (291444253499859705652459137980734722383521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (291444253499859705652459137980734722383521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291444253499859705652459137980734722383520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082E0LogPositive.lo = N3.frac (778078989719) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G034082E0LogPositive.hi = N3.frac (97259873715) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G034082E0LogValue.lo = N3.frac (778078989719) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G034082E0LogValue.hi = N3.frac (97259873715) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778078989719 : Int) * 549755813888 = (778078989719 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G034082E0LogPositive.lo = q11EdgeS004G034082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97259873715 : Int) * 68719476736 = (97259873715 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G034082E0LogPositive.hi = q11EdgeS004G034082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082E0AtanMagnitude : Rat := ((471360927020090350289 : Rat) / 263178893490000000000)
def q11EdgeS004G034082E0AtanReduced : Rat := ((263178893490000000000 : Rat) / 471360927020090350289)
def q11EdgeS004G034082E0AtanRatio : Rat := ((54996859959909649711 : Rat) / 1205900747530180700578)
def q11EdgeS004G034082E0AtanDown : Rat := ((3134051825 : Rat) / 68719476736)
def q11EdgeS004G034082E0AtanUp : Rat := ((50144829201 : Rat) / 1099511627776)
def q11EdgeS004G034082E0AtanIndex : Nat := 2
theorem q11EdgeS004G034082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082E0AtanArgument = q11EdgeS004G034082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082E0AtanArgument = N3.frac (471360927020090350289) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (0 : Int) * 263178893490000000000 ≤ (471360927020090350289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471360927020090350289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082E0AtanMagnitude = N3.frac (471360927020090350289) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (471360927020090350289 : Int) * 263178893490000000000 = (471360927020090350289 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082E0AtanArgument = q11EdgeS004G034082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082E0AtanMagnitude = q11EdgeS004G034082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G034082E0AtanMagnitude = N3.frac (471360927020090350289) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (1 : Int) * 263178893490000000000 < (471360927020090350289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208182033530090350288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263178893490000000000 * (471360927020090350289 : Int) = (263178893490000000000 : Int) * 1 * (471360927020090350289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082E0AtanMagnitude) = N3.frac (263178893490000000000) (471360927020090350289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082E0AtanReduced = N3.frac (263178893490000000000) (471360927020090350289) := rfl
  have hInt14 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263178893490000000000 : Int) * 471360927020090350289 = (263178893490000000000 : Int) * 471360927020090350289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082E0AtanMagnitude) = q11EdgeS004G034082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082E0AtanIndex_exact : atIdx q11EdgeS004G034082E0AtanReduced = q11EdgeS004G034082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G034082E0AtanReduced = N3.frac (263178893490000000000) (471360927020090350289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (471360927020090350289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471360927020090350288 rfl
  have hInt12 : (1 : Int) * 471360927020090350289 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1634070220899909649711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (471360927020090350289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471360927020090350288 rfl
  have hInt24 : (3 : Int) * 471360927020090350289 ≤ (263178893490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 691348366859728949133 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (471360927020090350289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471360927020090350288 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (263178893490000000000 : Int) * 8 < (5 : Int) * 471360927020090350289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251373487180451751444 rfl
  have hBridge37 : q11EdgeS004G034082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G034082E0AtanIndex]
theorem q11EdgeS004G034082E0AtanRatio_exact : (q11EdgeS004G034082E0AtanReduced - (q11EdgeS004G034082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082E0AtanReduced * ((q11EdgeS004G034082E0AtanIndex : Rat) / 4)) = q11EdgeS004G034082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G034082E0AtanReduced = N3.frac (263178893490000000000) (471360927020090350289) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G034082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G034082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (942721854040180700578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263178893490000000000 : Int) * 2 - (1 : Int) * 471360927020090350289) * (942721854040180700578 : Int) = (54996859959909649711 : Int) * 471360927020090350289 * 2 := rfl
  have hBridge16 : (q11EdgeS004G034082E0AtanReduced - ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (54996859959909649711) (942721854040180700578) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263178893490000000000 : Int) * (1 : Int) * (471360927020090350289 : Int) = (131589446745000000000 : Int) * 471360927020090350289 * 2 := rfl
  have hBridge22 : (q11EdgeS004G034082E0AtanReduced * ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (131589446745000000000) (471360927020090350289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 471360927020090350289 + (131589446745000000000 : Int) * 1) * (471360927020090350289 : Int) = (602950373765090350289 : Int) * 1 * 471360927020090350289 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082E0AtanReduced * ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (602950373765090350289) (471360927020090350289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (942721854040180700578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (471360927020090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1205900747530180700578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602950373765090350289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54996859959909649711 : Int) * 471360927020090350289 * (1205900747530180700578 : Int) = (54996859959909649711 : Int) * 942721854040180700578 * (602950373765090350289 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082E0AtanReduced - ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082E0AtanReduced * ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54996859959909649711) (1205900747530180700578) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082E0AtanRatio = N3.frac (54996859959909649711) (1205900747530180700578) := rfl
  have hInt35 : (1205900747530180700578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1205900747530180700578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54996859959909649711 : Int) * 1205900747530180700578 = (54996859959909649711 : Int) * 1205900747530180700578 := rfl
  have hBridge38 : ((q11EdgeS004G034082E0AtanReduced - ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082E0AtanReduced * ((q11EdgeS004G034082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082E0AtanDown_exact : rdn q11EdgeS004G034082E0AtanRatio = q11EdgeS004G034082E0AtanDown := by
  have hBridge1 : q11EdgeS004G034082E0AtanRatio = N3.frac (54996859959909649711) (1205900747530180700578) := rfl
  have hInt2 : 0 < (1205900747530180700578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50144829200 : Int) * 1205900747530180700578 ≤ (54996859959909649711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35743980011426695136 rfl
  have hInt4 : (54996859959909649711 : Int) * 1099511627776 < ((50144829200 : Int)+1) * 1205900747530180700578 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170156767518754005441 rfl
  have hBridge5 : (rdn q11EdgeS004G034082E0AtanRatio) = N3.frac (50144829200) 1099511627776 := root129_rdn_cert (50144829200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50144829200 : Int) * 68719476736 = (3134051825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082E0AtanRatio) = q11EdgeS004G034082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082E0AtanUp_exact : rup q11EdgeS004G034082E0AtanRatio = q11EdgeS004G034082E0AtanUp := by
  have hBridge1 : q11EdgeS004G034082E0AtanRatio = N3.frac (54996859959909649711) (1205900747530180700578) := rfl
  have hInt2 : 0 < (1205900747530180700578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50144829201 : Int)-1) * 1205900747530180700578 < (54996859959909649711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35743980011426695135 rfl
  have hInt4 : (54996859959909649711 : Int) * 1099511627776 ≤ (50144829201 : Int) * 1205900747530180700578 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170156767518754005442 rfl
  have hBridge5 : (rup q11EdgeS004G034082E0AtanRatio) = N3.frac (50144829201) 1099511627776 := root129_rup_cert (50144829201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082E0AtanUp = N3.frac (50144829201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50144829201 : Int) * 1099511627776 = (50144829201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082E0AtanRatio) = q11EdgeS004G034082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082E0AtanH0 : Rat := ((1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993 : Rat) / (693 * 2 ^ 360))
def q11EdgeS004G034082E0AtanH1 : Rat := ((114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311 : Rat) / (693 * 2 ^ 288))
def q11EdgeS004G034082E0AtanH2 : Rat := ((72873166363828478854002158181289603129016344999010316803917954585573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS004G034082E0AtanH3 : Rat := ((2204208253161081772595110181269431113988690559 : Rat) / (693 * 2 ^ 144))
def q11EdgeS004G034082E0AtanH4 : Rat := ((51857630783990024875031 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G034082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082E0AtanP1 : Rat := ((9822280841785830625 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G034082E0AtanP2 : Rat := ((96477200934912965466034641021187890625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G034082E0AtanP3 : Rat := ((947626162412117647808459930717503911372471733957275390625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G034082E0AtanP4 : Rat := ((9307850300235571177781687533953577999659583924376369252387207959136962890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G034082E0AtanP5 : Rat := ((91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G034082E0AtanP6 : Rat := ((897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G034082E0AtanH6_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 6 0 = q11EdgeS004G034082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082E0AtanH5_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 5 1 = q11EdgeS004G034082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9822280841785830625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH6)) = q11EdgeS004G034082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E0AtanDown ^ 2) 5 0 q11EdgeS004G034082E0AtanH6 q11EdgeS004G034082E0AtanH5 q11EdgeS004G034082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a7ce1f2a27b415a5 : q11EdgeS004G034082E0AtanH4 = N3.frac (51857630783990024875031) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanH4_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 4 2 = q11EdgeS004G034082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH4 = N3.frac (51857630783990024875031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a7ce1f2a27b415a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9822280841785830625 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-9822280841785830625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH5) = N3.frac (-9822280841785830625) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-9822280841785830625 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51857630783990024875031 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH5)) = N3.frac (51857630783990024875031) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51857630783990024875031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51857630783990024875031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH5)) = q11EdgeS004G034082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E0AtanDown ^ 2) 4 1 q11EdgeS004G034082E0AtanH5 q11EdgeS004G034082E0AtanH4 q11EdgeS004G034082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c0a0fe49a1d6230 : q11EdgeS004G034082E0AtanH3 = N3.frac (2204208253161081772595110181269431113988690559) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanH3_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 3 3 = q11EdgeS004G034082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH3 = N3.frac (2204208253161081772595110181269431113988690559) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0c0a0fe49a1d6230
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E0AtanH4 = N3.frac (51857630783990024875031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a7ce1f2a27b415a5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9822280841785830625 : Int) * (51857630783990024875031 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-509360213349988345275132531822382157624375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH4) = N3.frac (-509360213349988345275132531822382157624375) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-509360213349988345275132531822382157624375 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2204208253161081772595110181269431113988690559 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH4)) = N3.frac (2204208253161081772595110181269431113988690559) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2204208253161081772595110181269431113988690559 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2204208253161081772595110181269431113988690559 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH4)) = q11EdgeS004G034082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E0AtanDown ^ 2) 3 2 q11EdgeS004G034082E0AtanH4 q11EdgeS004G034082E0AtanH3 q11EdgeS004G034082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_14b32dbe6aa35f62 : q11EdgeS004G034082E0AtanH2 = N3.frac (72873166363828478854002158181289603129016344999010316803917954585573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanH2_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 2 4 = q11EdgeS004G034082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH2 = N3.frac (72873166363828478854002158181289603129016344999010316803917954585573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_14b32dbe6aa35f62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E0AtanH3 = N3.frac (2204208253161081772595110181269431113988690559) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0c0a0fe49a1d6230
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9822280841785830625 : Int) * (2204208253161081772595110181269431113988690559 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-21650352496330305531007000698801293595591222714043459063910569375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH3) = N3.frac (-21650352496330305531007000698801293595591222714043459063910569375) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-21650352496330305531007000698801293595591222714043459063910569375 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72873166363828478854002158181289603129016344999010316803917954585573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH3)) = N3.frac (72873166363828478854002158181289603129016344999010316803917954585573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72873166363828478854002158181289603129016344999010316803917954585573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72873166363828478854002158181289603129016344999010316803917954585573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH3)) = q11EdgeS004G034082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E0AtanDown ^ 2) 2 3 q11EdgeS004G034082E0AtanH3 q11EdgeS004G034082E0AtanH2 q11EdgeS004G034082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98083f501f8c064b : q11EdgeS004G034082E0AtanH1 = N3.frac (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanH1_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 1 5 = q11EdgeS004G034082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH1 = N3.frac (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_98083f501f8c064b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E0AtanH2 = N3.frac (72873166363828478854002158181289603129016344999010316803917954585573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_14b32dbe6aa35f62
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9822280841785830625 : Int) * (72873166363828478854002158181289603129016344999010316803917954585573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-143156141171140813825451069081474414640316513758500413746050316139450524321519089314625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH2) = N3.frac (-143156141171140813825451069081474414640316513758500413746050316139450524321519089314625) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-143156141171140813825451069081474414640316513758500413746050316139450524321519089314625 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH2)) = N3.frac (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH2)) = q11EdgeS004G034082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E0AtanDown ^ 2) 1 4 q11EdgeS004G034082E0AtanH2 q11EdgeS004G034082E0AtanH1 q11EdgeS004G034082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c583e0d5961ec543 : q11EdgeS004G034082E0AtanH0 = N3.frac (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanH0_exact : hsum (-q11EdgeS004G034082E0AtanDown ^ 2) 0 6 = q11EdgeS004G034082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge8 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (-9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082E0AtanH0 = N3.frac (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c583e0d5961ec543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082E0AtanH1 = N3.frac (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_98083f501f8c064b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9822280841785830625 : Int) * (114738511469489573524067848252834139648565054320428822315001128346180393285573690658821311 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-1126993883021791230254351138271309783555748816175041453318610381555880976062719658270149407491780763586449375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH1) = N3.frac (-1126993883021791230254351138271309783555748816175041453318610381555880976062719658270149407491780763586449375) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-1126993883021791230254351138271309783555748816175041453318610381555880976062719658270149407491780763586449375 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH1)) = N3.frac (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082E0AtanDown ^ 2)) * q11EdgeS004G034082E0AtanH1)) = q11EdgeS004G034082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082E0AtanDown ^ 2) 0 5 q11EdgeS004G034082E0AtanH1 q11EdgeS004G034082E0AtanH0 q11EdgeS004G034082E0AtanH1_exact hBridge33
theorem q11EdgeS004G034082E0AtanP0_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5dfbe70f4db772cf : q11EdgeS004G034082E0AtanP1 = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanP1_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP1 = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5dfbe70f4db772cf
  have hBridge2 : q11EdgeS004G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge10 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9822280841785830625 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0AtanP0 * (q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9822280841785830625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (9822280841785830625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E0AtanP0 * (q11EdgeS004G034082E0AtanDown ^ 2)) = q11EdgeS004G034082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0AtanDown ^ 2) 0 q11EdgeS004G034082E0AtanP0 q11EdgeS004G034082E0AtanP1 q11EdgeS004G034082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc0fac2eced28715 : q11EdgeS004G034082E0AtanP2 = N3.frac (96477200934912965466034641021187890625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanP2_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP2 = N3.frac (96477200934912965466034641021187890625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dc0fac2eced28715
  have hBridge2 : q11EdgeS004G034082E0AtanP1 = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5dfbe70f4db772cf
  have hBridge3 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge10 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9822280841785830625 : Int) * (9822280841785830625 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (96477200934912965466034641021187890625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0AtanP1 * (q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (96477200934912965466034641021187890625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96477200934912965466034641021187890625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (96477200934912965466034641021187890625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E0AtanP1 * (q11EdgeS004G034082E0AtanDown ^ 2)) = q11EdgeS004G034082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0AtanDown ^ 2) 1 q11EdgeS004G034082E0AtanP1 q11EdgeS004G034082E0AtanP2 q11EdgeS004G034082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50c1c1197edaac4f : q11EdgeS004G034082E0AtanP3 = N3.frac (947626162412117647808459930717503911372471733957275390625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanP3_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP3 = N3.frac (947626162412117647808459930717503911372471733957275390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_50c1c1197edaac4f
  have hBridge2 : q11EdgeS004G034082E0AtanP2 = N3.frac (96477200934912965466034641021187890625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dc0fac2eced28715
  have hBridge3 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge10 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96477200934912965466034641021187890625 : Int) * (9822280841785830625 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (947626162412117647808459930717503911372471733957275390625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0AtanP2 * (q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (947626162412117647808459930717503911372471733957275390625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (947626162412117647808459930717503911372471733957275390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (947626162412117647808459930717503911372471733957275390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E0AtanP2 * (q11EdgeS004G034082E0AtanDown ^ 2)) = q11EdgeS004G034082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0AtanDown ^ 2) 2 q11EdgeS004G034082E0AtanP2 q11EdgeS004G034082E0AtanP3 q11EdgeS004G034082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92be0fb2714e8b6d : q11EdgeS004G034082E0AtanP4 = N3.frac (9307850300235571177781687533953577999659583924376369252387207959136962890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanP4_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP4 = N3.frac (9307850300235571177781687533953577999659583924376369252387207959136962890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_92be0fb2714e8b6d
  have hBridge2 : q11EdgeS004G034082E0AtanP3 = N3.frac (947626162412117647808459930717503911372471733957275390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_50c1c1197edaac4f
  have hBridge3 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge10 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (947626162412117647808459930717503911372471733957275390625 : Int) * (9822280841785830625 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (9307850300235571177781687533953577999659583924376369252387207959136962890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0AtanP3 * (q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (9307850300235571177781687533953577999659583924376369252387207959136962890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9307850300235571177781687533953577999659583924376369252387207959136962890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (9307850300235571177781687533953577999659583924376369252387207959136962890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E0AtanP3 * (q11EdgeS004G034082E0AtanDown ^ 2)) = q11EdgeS004G034082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0AtanDown ^ 2) 3 q11EdgeS004G034082E0AtanP3 q11EdgeS004G034082E0AtanP4 q11EdgeS004G034082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e0c9093a650163a2 : q11EdgeS004G034082E0AtanP5 = N3.frac (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanP5_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP5 = N3.frac (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e0c9093a650163a2
  have hBridge2 : q11EdgeS004G034082E0AtanP4 = N3.frac (9307850300235571177781687533953577999659583924376369252387207959136962890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_92be0fb2714e8b6d
  have hBridge3 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge10 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9307850300235571177781687533953577999659583924376369252387207959136962890625 : Int) * (9822280841785830625 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0AtanP4 * (q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E0AtanP4 * (q11EdgeS004G034082E0AtanDown ^ 2)) = q11EdgeS004G034082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0AtanDown ^ 2) 4 q11EdgeS004G034082E0AtanP4 q11EdgeS004G034082E0AtanP5 q11EdgeS004G034082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c9345fa6275a7b53 : q11EdgeS004G034082E0AtanP6 = N3.frac (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanP6_exact : (q11EdgeS004G034082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G034082E0AtanP6 = N3.frac (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c9345fa6275a7b53
  have hBridge2 : q11EdgeS004G034082E0AtanP5 = N3.frac (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e0c9093a650163a2
  have hBridge3 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3134051825 : Int) * (3134051825 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9822280841785830625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082E0AtanDown ^ 2) = (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanDown) := pow_two q11EdgeS004G034082E0AtanDown
  have hBridge10 : (q11EdgeS004G034082E0AtanDown ^ 2) = N3.frac (9822280841785830625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91424319682214342385057430891268935797816884622892345203397001235347923868047490024566650390625 : Int) * (9822280841785830625 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082E0AtanP5 * (q11EdgeS004G034082E0AtanDown ^ 2)) = N3.frac (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082E0AtanP5 * (q11EdgeS004G034082E0AtanDown ^ 2)) = q11EdgeS004G034082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082E0AtanDown ^ 2) 5 q11EdgeS004G034082E0AtanP5 q11EdgeS004G034082E0AtanP6 q11EdgeS004G034082E0AtanP5_exact hBridge19
def q11EdgeS004G034082E0AtanSeries : QI := ⟨((312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675 : Rat) / (9009 * 2 ^ 468)), ((312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS004G034082E0AtanShifted : QI := ⟨((1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103 : Rat) / (4295825958251953125 * 2 ^ 468)), ((333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS004G034082E0AtanPositive : QI := ⟨((695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931 : Rat) / (859165191650390625 * 2 ^ 468)), ((3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G034082E0AtanValue : QI := ⟨((1167212782595 : Rat) / 1099511627776), ((1167212782597 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3c370fe3e38b0349 : q11EdgeS004G034082E0AtanSeries.lo = N3.frac (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65e881eec0943cd2 : q11EdgeS004G034082E0AtanSeries.hi = N3.frac (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanSeries_exact : atser q11EdgeS004G034082E0AtanRatio = q11EdgeS004G034082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082E0AtanRatio q11EdgeS004G034082E0AtanDown q11EdgeS004G034082E0AtanUp q11EdgeS004G034082E0AtanH0 q11EdgeS004G034082E0AtanP6 q11EdgeS004G034082E0AtanSeries
    q11EdgeS004G034082E0AtanDown_exact q11EdgeS004G034082E0AtanUp_exact q11EdgeS004G034082E0AtanH0_exact q11EdgeS004G034082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E0AtanDown = N3.frac (3134051825) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G034082E0AtanUp = N3.frac (50144829201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082E0AtanH0 = N3.frac (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c583e0d5961ec543
  have hBridge7 : q11EdgeS004G034082E0AtanP6 = N3.frac (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c9345fa6275a7b53
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3134051825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3134051825 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3134051825 : Int) * (1626413015979244635697155702436739250187792257577290628946834032890264973428360931662073256473152930437544488993 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (5097262680933505812628130976531019594100181917580977774206223028751844964706731084634220972733378005141884354247204062225 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanH0) = N3.frac (5097262680933505812628130976531019594100181917580977774206223028751844964706731084634220972733378005141884354247204062225) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3134051825 : Int) * (897995343687917173940238146188406093843536010318826308375644994289712462182148704452119806075067579746246337890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) = N3.frac (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) / (13 : Rat)) = N3.frac (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5097262680933505812628130976531019594100181917580977774206223028751844964706731084634220972733378005141884354247204062225 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanH0) - ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) / (13 : Rat))) = N3.frac (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5097262680933505812628130976531019594100181917580977774206223028751844964706731084634220972733378005141884354247204062225 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (2814363945726619049436245802996390912251455297592936423622702979905787920827206629609551703348211635302056372165679931640625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (312924851704694561328874407942398041877412758010320756191451532646074560425378332279271391223744545580707734253610686416620210007420524907989925 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanH0) + ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) / (13 : Rat))) = N3.frac (312924851704694561328874407942398041877412758010320756191451532646074560425378332279271391223744545580707734253610686416620210007420524907989925) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50144829201 : Int) * 68719476736 - (3134051825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS004G034082E0AtanUp - q11EdgeS004G034082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((312924851704694561328874407942398041877412758010320756191451532646074560425378332279271391223744545580707734253610686416620210007420524907989925 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanH0) + ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G034082E0AtanUp - q11EdgeS004G034082E0AtanDown)) = N3.frac (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082E0AtanSeries.lo = N3.frac (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c370fe3e38b0349
  have hBridge52 : q11EdgeS004G034082E0AtanSeries.hi = N3.frac (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65e881eec0943cd2
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanH0) - ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) / (13 : Rat))) = q11EdgeS004G034082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanH0) + ((q11EdgeS004G034082E0AtanDown * q11EdgeS004G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G034082E0AtanUp - q11EdgeS004G034082E0AtanDown)) = q11EdgeS004G034082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79d90da67b9b5858 : q11EdgeS004G034082E0AtanShifted.lo = N3.frac (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9725ee27f51f954d : q11EdgeS004G034082E0AtanShifted.hi = N3.frac (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanShifted_exact : atanS q11EdgeS004G034082E0AtanReduced = q11EdgeS004G034082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082E0AtanReduced q11EdgeS004G034082E0AtanRatio q11EdgeS004G034082E0AtanIndex q11EdgeS004G034082E0AtanSeries q11EdgeS004G034082E0AtanShifted
    q11EdgeS004G034082E0AtanIndex_exact q11EdgeS004G034082E0AtanRatio_exact q11EdgeS004G034082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082E0AtanSeries.lo = N3.frac (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c370fe3e38b0349
  have hBridge9 : q11EdgeS004G034082E0AtanSeries.hi = N3.frac (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_65e881eec0943cd2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (312924851704694557428165979165304039358776075057322951810934490182264677284312002129849332957236156941869073412989359887970078185788139654083675 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G034082E0AtanSeries.lo) = N3.frac (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (312924851710939306647458013209883525223649018281385471594466715527502273060817613119776611533236327936855782618380535771508031202072331954949029 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G034082E0AtanSeries.hi) = N3.frac (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082E0AtanShifted.lo = N3.frac (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79d90da67b9b5858
  have hBridge21 : q11EdgeS004G034082E0AtanShifted.hi = N3.frac (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9725ee27f51f954d
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G034082E0AtanSeries.lo) = q11EdgeS004G034082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G034082E0AtanSeries.hi) = q11EdgeS004G034082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d3a8d98f938b03f : q11EdgeS004G034082E0AtanPositive.lo = N3.frac (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef8b8ec8522d2b27 : q11EdgeS004G034082E0AtanPositive.hi = N3.frac (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082E0AtanPositive_exact : atanP q11EdgeS004G034082E0AtanMagnitude = q11EdgeS004G034082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082E0AtanMagnitude q11EdgeS004G034082E0AtanReduced q11EdgeS004G034082E0AtanShifted q11EdgeS004G034082E0AtanPositive
    q11EdgeS004G034082E0AtanReduced_exact q11EdgeS004G034082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E0AtanMagnitude = N3.frac (471360927020090350289) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (1 : Int) * 263178893490000000000 < (471360927020090350289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208182033530090350288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082E0AtanShifted.lo = N3.frac (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79d90da67b9b5858
  have hBridge24 : q11EdgeS004G034082E0AtanShifted.hi = N3.frac (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9725ee27f51f954d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) - (333443469721148522673266358611761616968209902500770554837763747768930384008088017101296512516612759698961831819989537773574629518371464157609044910397112461461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082E0AtanShifted.hi) = N3.frac (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1667217348602764884891639351054193301842357689066861612023536780469367248559828987546680180534573810543672802113379698992875233710515766106040775035812260558103 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082E0AtanShifted.lo) = N3.frac (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082E0AtanPositive.lo = N3.frac (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d3a8d98f938b03f
  have hBridge46 : q11EdgeS004G034082E0AtanPositive.hi = N3.frac (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef8b8ec8522d2b27
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082E0AtanShifted.hi) = q11EdgeS004G034082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082E0AtanShifted.lo) = q11EdgeS004G034082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082E0AtanValue_exact : atanI q11EdgeS004G034082E0AtanArgument = q11EdgeS004G034082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082E0AtanArgument q11EdgeS004G034082E0AtanMagnitude q11EdgeS004G034082E0AtanPositive q11EdgeS004G034082E0AtanValue
    q11EdgeS004G034082E0AtanMagnitude_exact q11EdgeS004G034082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E0AtanArgument = N3.frac (471360927020090350289) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (0 : Int) * 263178893490000000000 ≤ (471360927020090350289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471360927020090350289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082E0AtanPositive.lo = N3.frac (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d3a8d98f938b03f
  have hBridge10 : q11EdgeS004G034082E0AtanPositive.hi = N3.frac (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef8b8ec8522d2b27
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1167212782595 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31667819949858250966328455362865631490792333961509079530185070403245173113358878550270566056839797145457373073282515176280385941703351403890630434981419155456 rfl
  have hInt13 : (695128112783562820079255854422128311796917086825765514381968461306698781884294722248117008105383054886127262264139946030615277405703621996953031412423925421931 : Int) * 1099511627776 < ((1167212782595 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 623141186768053996729557363163437653508403167881695760977409450038592761548001310574294951531189799068233582641802684524040936665515592186509369565018580844543 rfl
  have hBridge14 : (rdn q11EdgeS004G034082E0AtanPositive.lo) = N3.frac (1167212782595) 1099511627776 := root129_rdn_cert (1167212782595 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1167212782597 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158341166443015467280625110918227041897970403699709229379262239612841364782486505363445079201470140694192269580713360040475669739306501322589020840021869985791 rfl
  have hInt17 : (3475640563920791828887341939283204148175674403028976316200104152454858701914774572211433370941939267109886806246968459933416574802736794659277639643473402448617 : Int) * 1099511627776 ≤ (1167212782597 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3115703867146545771198803981713289383098007105516314973158710362596348308524314440259382508738677840374262508994712638461130943296788216629410979159978130014208 rfl
  have hBridge18 : (rup q11EdgeS004G034082E0AtanPositive.hi) = N3.frac (1167212782597) 1099511627776 := root129_rup_cert (1167212782597 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082E0AtanValue.lo = N3.frac (1167212782595) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082E0AtanValue.hi = N3.frac (1167212782597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1167212782595 : Int) * 1099511627776 = (1167212782595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082E0AtanPositive.lo) = q11EdgeS004G034082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1167212782597 : Int) * 1099511627776 = (1167212782597 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082E0AtanPositive.hi) = q11EdgeS004G034082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082E0 : EV := ⟨⟨((146289569577 : Rat) / 274877906944), ((585158278313 : Rat) / 1099511627776)⟩, ⟨((778078989719 : Rat) / 1099511627776), ((97259873715 : Rat) / 137438953472)⟩, ⟨((1167212782595 : Rat) / 1099511627776), ((1167212782597 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082E0AtU_exact : edge q11EdgeS004G034082E0U q11EdgeS004G034082Y = q11EdgeS004G034082E0 := by
  refine q11Edge082_exact q11EdgeS004G034082E0U q11EdgeS004G034082Y q11EdgeS004G034082E0LogArgument q11EdgeS004G034082E0AtanArgument q11EdgeS004G034082E0LogValue q11EdgeS004G034082E0AtanValue q11EdgeS004G034082E0
    q11EdgeS004G034082E0LogArgument_exact q11EdgeS004G034082E0AtanArgument_exact q11EdgeS004G034082E0LogValue_exact q11EdgeS004G034082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082E0U = N3.frac (471360927020090350289) (266039101064644805000) := rfl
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
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (471360927020090350289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471360927020090350289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082E0LogValue.lo = N3.frac (778078989719) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G034082E0LogValue.hi = N3.frac (97259873715) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778078989719 : Int) * (1099511627776 : Int) = (778078989719 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) = N3.frac (778078989719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (97259873715 : Int) * (137438953472 : Int) = (97259873715 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) = N3.frac (97259873715) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082E0AtanValue.lo = N3.frac (1167212782595) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082E0AtanValue.hi = N3.frac (1167212782597) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778078989719 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321432638057 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) - (1 : Rat)) = N3.frac (-321432638057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (471360927020090350289 : Int) * (-321432638057 : Int) * (292513085063651384148812103680000 : Int) = (-151510786249060693131882482348473 : Int) * 266039101064644805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) - (1 : Rat))) = N3.frac (-151510786249060693131882482348473) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (1167212782595 : Int) * (457051695411955287732518912 : Int) = (479977763423025048135234375 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.lo) = N3.frac (479977763423025048135234375) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-151510786249060693131882482348473 : Int) * 457051695411955287732518912 + (479977763423025048135234375 : Int) * 292513085063651384148812103680000) * (292513085063651384148812103680000 : Int) = (155674982341675337674667517651527 : Int) * 292513085063651384148812103680000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.lo)) = N3.frac (155674982341675337674667517651527) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((97259873715 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40179079757 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) - (1 : Rat)) = N3.frac (-40179079757) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (36564135632956423018601512960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (471360927020090350289 : Int) * (-40179079757 : Int) * (36564135632956423018601512960000 : Int) = (-18938848281073666525607798999773 : Int) * 266039101064644805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) - (1 : Rat))) = N3.frac (-18938848281073666525607798999773) (36564135632956423018601512960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (1167212782597 : Int) * (457051695411955287732518912 : Int) = (479977763423847482177390625 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.hi) = N3.frac (479977763423847482177390625) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36564135632956423018601512960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (36564135632956423018601512960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18938848281073666525607798999773 : Int) * 457051695411955287732518912 + (479977763423847482177390625 : Int) * 36564135632956423018601512960000) * (36564135632956423018601512960000 : Int) = (19459372792834132048583451000227 : Int) * 36564135632956423018601512960000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.hi)) = N3.frac (19459372792834132048583451000227) (36564135632956423018601512960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (292513085063651384148812103680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (585158278308 : Int) * 292513085063651384148812103680000 ≤ (155674982341675337674667517651527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87712189148128399843273528573952 rfl
  have hInt80 : (155674982341675337674667517651527 : Int) * 1099511627776 < ((585158278308 : Int)+1) * 292513085063651384148812103680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204800895915522984305538575106047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.lo))) = N3.frac (585158278308) 1099511627776 := root129_rdn_cert (585158278308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36564135632956423018601512960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((585158278313 : Int)-1) * 36564135632956423018601512960000 < (19459372792834132048583451000227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832897023292450563169191985151 rfl
  have hInt84 : (19459372792834132048583451000227 : Int) * 1099511627776 ≤ (585158278313 : Int) * 36564135632956423018601512960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34731238609663972455432320974848 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.hi))) = N3.frac (585158278313) 1099511627776 := root129_rup_cert (585158278313 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082E0.g.lo = N3.frac (146289569577) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (585158278308 : Int) * 274877906944 = (146289569577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.lo))) = q11EdgeS004G034082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082E0.g.hi = N3.frac (585158278313) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (585158278313 : Int) * 1099511627776 = (585158278313 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082E0AtanValue.hi))) = q11EdgeS004G034082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082E0.l.lo = N3.frac (778078989719) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778078989719 : Int) * 1099511627776 = (778078989719 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.lo) = q11EdgeS004G034082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082E0.l.hi = N3.frac (97259873715) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (97259873715 : Int) * 137438953472 = (97259873715 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082E0LogValue.hi) = q11EdgeS004G034082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082E0.a.lo = N3.frac (1167212782595) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1167212782595 : Int) * 1099511627776 = (1167212782595 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082E0AtanValue.lo = q11EdgeS004G034082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082E0.a.hi = N3.frac (1167212782597) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1167212782597 : Int) * 1099511627776 = (1167212782597 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082E0AtanValue.hi = q11EdgeS004G034082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082E0_exact : edge (q11EdgeS004G034082X) q11EdgeS004G034082Y = q11EdgeS004G034082E0 := by
  rw [q11EdgeS004G034082E0U_exact]
  exact q11EdgeS004G034082E0AtU_exact

end Li2Lean.P0.Q11Data
end
