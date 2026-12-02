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
def q11EdgeS004G034082P08U : Rat := ((138812050689284344039 : Rat) / 266039101064644805000)
def q11EdgeS004G034082P08LogArgument : Rat := ((88531915395185210513130646837274514833521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082P08AtanArgument : Rat := ((138812050689284344039 : Rat) / 263178893490000000000)
theorem q11EdgeS004G034082P08U_exact : q11EdgeS004G034082X - pinnedEdge 8 = q11EdgeS004G034082P08U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (40 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (138812050689284344039 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 8) = N3.frac (138812050689284344039) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P08U = N3.frac (138812050689284344039) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138812050689284344039 : Int) * 266039101064644805000 = (138812050689284344039 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 8) = q11EdgeS004G034082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P08LogArgument_exact : q11EdgeS004G034082P08U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P08LogArgument := by
  have hBridge1 : q11EdgeS004G034082P08U = N3.frac (138812050689284344039) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138812050689284344039 : Int) * (138812050689284344039 : Int) * (70776803295284292617219560813488025000000 : Int) = (19268785416564446133030646837274514833521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082P08U * q11EdgeS004G034082P08U) = N3.frac (19268785416564446133030646837274514833521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08U ^ 2) = (q11EdgeS004G034082P08U * q11EdgeS004G034082P08U) := pow_two q11EdgeS004G034082P08U
  have hBridge8 : (q11EdgeS004G034082P08U ^ 2) = N3.frac (19268785416564446133030646837274514833521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19268785416564446133030646837274514833521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (88531915395185210513130646837274514833521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P08U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P08LogArgument = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88531915395185210513130646837274514833521 : Int) * 70776803295284292617219560813488025000000 = (88531915395185210513130646837274514833521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P08U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P08AtanArgument_exact : q11EdgeS004G034082P08U / q11EdgeS004G034082Y = q11EdgeS004G034082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P08U = N3.frac (138812050689284344039) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138812050689284344039 : Int) * 53207820212928961 * (263178893490000000000 : Int) = (138812050689284344039 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P08U / q11EdgeS004G034082Y) = N3.frac (138812050689284344039) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P08AtanArgument = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hInt10 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138812050689284344039 : Int) * 263178893490000000000 = (138812050689284344039 : Int) * 263178893490000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P08U / q11EdgeS004G034082Y) = q11EdgeS004G034082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P08LogK : Int := 0
def q11EdgeS004G034082P08LogDown : Rat := ((343833946555 : Rat) / 274877906944)
def q11EdgeS004G034082P08LogUp : Rat := ((1375335786221 : Rat) / 1099511627776)
def q11EdgeS004G034082P08LogY : Rat := ((68956039611 : Rat) / 618711853499)
theorem q11EdgeS004G034082P08LogK_exact : logRed q11EdgeS004G034082P08LogArgument = q11EdgeS004G034082P08LogK := by
  have hBridge1 : q11EdgeS004G034082P08LogArgument = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18650229649435274914932087535834993508881 : Int) * 88531915395185210513130646837274514833521 + (-23328837649475904753613384773961397905254 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P08LogArgument.num = (88531915395185210513130646837274514833521 : Int) ∧ q11EdgeS004G034082P08LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (18650229649435274914932087535834993508881) (-23328837649475904753613384773961397905254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 88531915395185210513130646837274514833521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (88531915395185210513130646837274514833521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 88531915395185210513130646837274514833521 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88531915395185210513130646837274514833521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (88531915395185210513130646837274514833521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P08LogArgument / pow2z (1 : Int)) = N3.frac (88531915395185210513130646837274514833521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (141553606590568585234439121626976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141553606590568585234439121626976049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (88531915395185210513130646837274514833521 : Int) * 3 ≤ (4 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300618680176718709398364545996080655499437 rfl
  have hBridge42 : (q11EdgeS004G034082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (141553606590568585234439121626976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141553606590568585234439121626976049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (88531915395185210513130646837274514833521 : Int) * 3 < (2 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17511466995581538929486302742128555499436 rfl
  have hBridge46 : (q11EdgeS004G034082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 88531915395185210513130646837274514833521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G034082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G034082P08LogDown_exact : rdn (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK) = q11EdgeS004G034082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogArgument = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88531915395185210513130646837274514833521 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (88531915395185210513130646837274514833521 : Int) * 70776803295284292617219560813488025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK) = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70776803295284292617219560813488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1375335786220 : Int) * 70776803295284292617219560813488025000000 ≤ (88531915395185210513130646837274514833521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29095719173299544021832352035316859479296 rfl
  have hInt18 : (88531915395185210513130646837274514833521 : Int) * 1099511627776 < ((1375335786220 : Int)+1) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41681084121984748595387208778171165520703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK)) = N3.frac (1375335786220) 1099511627776 := root129_rdn_cert (1375335786220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P08LogDown = N3.frac (343833946555) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375335786220 : Int) * 274877906944 = (343833946555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK)) = q11EdgeS004G034082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P08LogUp_exact : rup (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK) = q11EdgeS004G034082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogArgument = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88531915395185210513130646837274514833521 : Int) * 1 * (70776803295284292617219560813488025000000 : Int) = (88531915395185210513130646837274514833521 : Int) * 70776803295284292617219560813488025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK) = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70776803295284292617219560813488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1375335786221 : Int)-1) * 70776803295284292617219560813488025000000 < (88531915395185210513130646837274514833521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29095719173299544021832352035316859479295 rfl
  have hInt18 : (88531915395185210513130646837274514833521 : Int) * 1099511627776 ≤ (1375335786221 : Int) * 70776803295284292617219560813488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41681084121984748595387208778171165520704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK)) = N3.frac (1375335786221) 1099511627776 := root129_rup_cert (1375335786221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P08LogUp = N3.frac (1375335786221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375335786221 : Int) * 1099511627776 = (1375335786221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P08LogArgument / pow2z q11EdgeS004G034082P08LogK)) = q11EdgeS004G034082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P08LogY_exact : logCoordinate q11EdgeS004G034082P08LogDown = q11EdgeS004G034082P08LogY := by
  have hBridge1 : q11EdgeS004G034082P08LogDown = N3.frac (343833946555) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((343833946555 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (68956039611 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P08LogDown - (1 : Rat)) = N3.frac (68956039611) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((343833946555 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (618711853499 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P08LogDown + (1 : Rat)) = N3.frac (618711853499) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68956039611 : Int) * 274877906944 * (618711853499 : Int) = (68956039611 : Int) * 274877906944 * (618711853499 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P08LogDown - (1 : Rat)) / (q11EdgeS004G034082P08LogDown + (1 : Rat))) = N3.frac (68956039611) (618711853499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P08LogDown = ((q11EdgeS004G034082P08LogDown - (1 : Rat)) / (q11EdgeS004G034082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P08LogDown = N3.frac (68956039611) (618711853499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt23 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68956039611 : Int) * 618711853499 = (68956039611 : Int) * 618711853499 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P08LogDown = q11EdgeS004G034082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P08LogH0 : Rat := ((3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092 : Rat) / 3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385)
def q11EdgeS004G034082P08LogH1 : Rat := ((8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801 : Rat) / 24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155)
def q11EdgeS004G034082P08LogH2 : Rat := ((4358076453991504621762333372337890688877022596131212983897811240071739232 : Rat) / 21596896565084901326937768974569093854036761950100718449163026870112165385)
def q11EdgeS004G034082P08LogH3 : Rat := ((1627662112255625839128394691717919336544579952711 : Rat) / 11283516570758266638544607668680898550217308622077)
def q11EdgeS004G034082P08LogH4 : Rat := ((4253642352851352633254900 : Rat) / 37897631408356635815757099)
def q11EdgeS004G034082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P08LogP1 : Rat := ((4754935398833801031321 : Rat) / 382804357660168038543001)
def q11EdgeS004G034082P08LogP2 : Rat := ((22609410647082758482129483361347963223005041 : Rat) / 146539176243613852448631268424427253898926086001)
def q11EdgeS004G034082P08LogP3 : Rat := ((107506287032583643657259832836762579099221678827425700298581889161 : Rat) / 56095835233986756693344854479400243776718862208053814153670199662629001)
def q11EdgeS004G034082P08LogP4 : Rat := ((511185449808419199622982649651704351948824814401264470559374772861809657894214311411681 : Rat) / 21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001)
def q11EdgeS004G034082P08LogP5 : Rat := ((2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601 : Rat) / 8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001)
def q11EdgeS004G034082P08LogP6 : Rat := ((11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921 : Rat) / 3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001)
theorem q11EdgeS004G034082P08LogH6_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 6 0 = q11EdgeS004G034082P08LogH6 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P08LogH5_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 5 1 = q11EdgeS004G034082P08LogH5 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4754935398833801031321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 382804357660168038543001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH6)) = q11EdgeS004G034082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 5 0 q11EdgeS004G034082P08LogH6 q11EdgeS004G034082P08LogH5 q11EdgeS004G034082P08LogH6_exact hBridge32
theorem q11EdgeS004G034082P08LogH4_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 4 2 = q11EdgeS004G034082P08LogH4 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH4 = N3.frac (4253642352851352633254900) (37897631408356635815757099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4210847934261848423973011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4754935398833801031321 : Int) * (1 : Int) * (4210847934261848423973011 : Int) = (4754935398833801031321 : Int) * 382804357660168038543001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH5) = N3.frac (4754935398833801031321) (4210847934261848423973011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4210847934261848423973011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37897631408356635815757099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4210847934261848423973011 + (4754935398833801031321 : Int) * 9) * (37897631408356635815757099 : Int) = (4253642352851352633254900 : Int) * 9 * 4210847934261848423973011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH5)) = N3.frac (4253642352851352633254900) (37897631408356635815757099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37897631408356635815757099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37897631408356635815757099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4253642352851352633254900 : Int) * 37897631408356635815757099 = (4253642352851352633254900 : Int) * 37897631408356635815757099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH5)) = q11EdgeS004G034082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 4 1 q11EdgeS004G034082P08LogH5 q11EdgeS004G034082P08LogH4 q11EdgeS004G034082P08LogH5_exact hBridge32
theorem q11EdgeS004G034082P08LogH3_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 3 3 = q11EdgeS004G034082P08LogH3 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH3 = N3.frac (1627662112255625839128394691717919336544579952711) (11283516570758266638544607668680898550217308622077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P08LogH4 = N3.frac (4253642352851352633254900) (37897631408356635815757099) := rfl
  have hInt19 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37897631408356635815757099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1611930938679752376934943952668699792888186946011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4754935398833801031321 : Int) * (4253642352851352633254900 : Int) * (1611930938679752376934943952668699792888186946011 : Int) = (2247310510839066027635819864174220522341858100 : Int) * 382804357660168038543001 * 37897631408356635815757099 := rfl
  have hBridge23 : ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH4) = N3.frac (2247310510839066027635819864174220522341858100) (1611930938679752376934943952668699792888186946011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1611930938679752376934943952668699792888186946011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11283516570758266638544607668680898550217308622077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1611930938679752376934943952668699792888186946011 + (2247310510839066027635819864174220522341858100 : Int) * 7) * (11283516570758266638544607668680898550217308622077 : Int) = (1627662112255625839128394691717919336544579952711 : Int) * 7 * 1611930938679752376934943952668699792888186946011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH4)) = N3.frac (1627662112255625839128394691717919336544579952711) (11283516570758266638544607668680898550217308622077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11283516570758266638544607668680898550217308622077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11283516570758266638544607668680898550217308622077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1627662112255625839128394691717919336544579952711 : Int) * 11283516570758266638544607668680898550217308622077 = (1627662112255625839128394691717919336544579952711 : Int) * 11283516570758266638544607668680898550217308622077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH4)) = q11EdgeS004G034082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 3 2 q11EdgeS004G034082P08LogH4 q11EdgeS004G034082P08LogH3 q11EdgeS004G034082P08LogH4_exact hBridge32
theorem q11EdgeS004G034082P08LogH2_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 2 4 = q11EdgeS004G034082P08LogH2 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH2 = N3.frac (4358076453991504621762333372337890688877022596131212983897811240071739232) (21596896565084901326937768974569093854036761950100718449163026870112165385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P08LogH3 = N3.frac (1627662112255625839128394691717919336544579952711) (11283516570758266638544607668680898550217308622077) := rfl
  have hInt19 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11283516570758266638544607668680898550217308622077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4319379313016980265387553794913818770807352390020143689832605374022433077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4754935398833801031321 : Int) * (1627662112255625839128394691717919336544579952711 : Int) * (4319379313016980265387553794913818770807352390020143689832605374022433077 : Int) = (7739428194904871274955915484814383613934041222213858813041173209861231 : Int) * 382804357660168038543001 * 11283516570758266638544607668680898550217308622077 := rfl
  have hBridge23 : ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH3) = N3.frac (7739428194904871274955915484814383613934041222213858813041173209861231) (4319379313016980265387553794913818770807352390020143689832605374022433077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4319379313016980265387553794913818770807352390020143689832605374022433077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21596896565084901326937768974569093854036761950100718449163026870112165385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4319379313016980265387553794913818770807352390020143689832605374022433077 + (7739428194904871274955915484814383613934041222213858813041173209861231 : Int) * 5) * (21596896565084901326937768974569093854036761950100718449163026870112165385 : Int) = (4358076453991504621762333372337890688877022596131212983897811240071739232 : Int) * 5 * 4319379313016980265387553794913818770807352390020143689832605374022433077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH3)) = N3.frac (4358076453991504621762333372337890688877022596131212983897811240071739232) (21596896565084901326937768974569093854036761950100718449163026870112165385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21596896565084901326937768974569093854036761950100718449163026870112165385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21596896565084901326937768974569093854036761950100718449163026870112165385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4358076453991504621762333372337890688877022596131212983897811240071739232 : Int) * 21596896565084901326937768974569093854036761950100718449163026870112165385 = (4358076453991504621762333372337890688877022596131212983897811240071739232 : Int) * 21596896565084901326937768974569093854036761950100718449163026870112165385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH3)) = q11EdgeS004G034082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 2 3 q11EdgeS004G034082P08LogH3 q11EdgeS004G034082P08LogH2 q11EdgeS004G034082P08LogH3_exact hBridge32
theorem q11EdgeS004G034082P08LogH1_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 1 5 = q11EdgeS004G034082P08LogH1 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH1 = N3.frac (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801) (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P08LogH2 = N3.frac (4358076453991504621762333372337890688877022596131212983897811240071739232) (21596896565084901326937768974569093854036761950100718449163026870112165385) := rfl
  have hInt19 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21596896565084901326937768974569093854036761950100718449163026870112165385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8267386117050415146855034475490241322334280588687671659476750665828008397679784260644740546220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4754935398833801031321 : Int) * (4358076453991504621762333372337890688877022596131212983897811240071739232 : Int) * (8267386117050415146855034475490241322334280588687671659476750665828008397679784260644740546220385 : Int) = (20722372001908292359212203255804122039602708760461587053806932930752089712108536429667776485472 : Int) * 382804357660168038543001 * 21596896565084901326937768974569093854036761950100718449163026870112165385 := rfl
  have hBridge23 : ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH2) = N3.frac (20722372001908292359212203255804122039602708760461587053806932930752089712108536429667776485472) (8267386117050415146855034475490241322334280588687671659476750665828008397679784260644740546220385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8267386117050415146855034475490241322334280588687671659476750665828008397679784260644740546220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8267386117050415146855034475490241322334280588687671659476750665828008397679784260644740546220385 + (20722372001908292359212203255804122039602708760461587053806932930752089712108536429667776485472 : Int) * 3) * (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 : Int) = (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801 : Int) * 3 * 8267386117050415146855034475490241322334280588687671659476750665828008397679784260644740546220385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH2)) = N3.frac (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801) (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801 : Int) * 24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 = (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801 : Int) * 24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH2)) = q11EdgeS004G034082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 1 4 q11EdgeS004G034082P08LogH2 q11EdgeS004G034082P08LogH1 q11EdgeS004G034082P08LogH2_exact hBridge32
theorem q11EdgeS004G034082P08LogH0_exact : hsum (q11EdgeS004G034082P08LogY ^ 2) 0 6 = q11EdgeS004G034082P08LogH0 := by
  have hBridge1 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt2 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge6 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge8 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P08LogH0 = N3.frac (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092) (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P08LogH1 = N3.frac (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801) (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155) := rfl
  have hInt19 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4754935398833801031321 : Int) * (8329553233056140023932671085257653688453088714969056420638171464620264666816109869933743875676801 : Int) * (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) = (13202162508109724665735801444209713415601654452560514616273575033748915082850868840010794508043111698593260760224694707 : Int) * 382804357660168038543001 * 24802158351151245440565103426470723967002841766063014978430251997484025193039352781934221638661155 := rfl
  have hBridge23 : ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH1) = N3.frac (13202162508109724665735801444209713415601654452560514616273575033748915082850868840010794508043111698593260760224694707) (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 + (13202162508109724665735801444209713415601654452560514616273575033748915082850868840010794508043111698593260760224694707 : Int) * 1) * (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) = (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092 : Int) * 1 * 3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH1)) = N3.frac (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092) (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092 : Int) * 3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 = (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092 : Int) * 3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P08LogY ^ 2) * q11EdgeS004G034082P08LogH1)) = q11EdgeS004G034082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 0 5 q11EdgeS004G034082P08LogH1 q11EdgeS004G034082P08LogH0 q11EdgeS004G034082P08LogH1_exact hBridge32
theorem q11EdgeS004G034082P08LogP0_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P08LogP0 := by
  have hBridge1 : q11EdgeS004G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P08LogP1_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P08LogP1 := by
  have hBridge1 : q11EdgeS004G034082P08LogP1 = N3.frac (4754935398833801031321) (382804357660168038543001) := rfl
  have hBridge2 : q11EdgeS004G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt4 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge8 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge10 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4754935398833801031321 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 1 * 382804357660168038543001 := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogP0 * (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4754935398833801031321 : Int) * 382804357660168038543001 = (4754935398833801031321 : Int) * 382804357660168038543001 := rfl
  have hBridge19 : (q11EdgeS004G034082P08LogP0 * (q11EdgeS004G034082P08LogY ^ 2)) = q11EdgeS004G034082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 0 q11EdgeS004G034082P08LogP0 q11EdgeS004G034082P08LogP1 q11EdgeS004G034082P08LogP0_exact hBridge19
theorem q11EdgeS004G034082P08LogP2_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P08LogP2 := by
  have hBridge1 : q11EdgeS004G034082P08LogP2 = N3.frac (22609410647082758482129483361347963223005041) (146539176243613852448631268424427253898926086001) := rfl
  have hBridge2 : q11EdgeS004G034082P08LogP1 = N3.frac (4754935398833801031321) (382804357660168038543001) := rfl
  have hBridge3 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt4 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge8 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge10 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge9.trans hBridge8
  have hInt11 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146539176243613852448631268424427253898926086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4754935398833801031321 : Int) * (4754935398833801031321 : Int) * (146539176243613852448631268424427253898926086001 : Int) = (22609410647082758482129483361347963223005041 : Int) * 382804357660168038543001 * 382804357660168038543001 := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogP1 * (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (22609410647082758482129483361347963223005041) (146539176243613852448631268424427253898926086001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146539176243613852448631268424427253898926086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146539176243613852448631268424427253898926086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22609410647082758482129483361347963223005041 : Int) * 146539176243613852448631268424427253898926086001 = (22609410647082758482129483361347963223005041 : Int) * 146539176243613852448631268424427253898926086001 := rfl
  have hBridge19 : (q11EdgeS004G034082P08LogP1 * (q11EdgeS004G034082P08LogY ^ 2)) = q11EdgeS004G034082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 1 q11EdgeS004G034082P08LogP1 q11EdgeS004G034082P08LogP2 q11EdgeS004G034082P08LogP1_exact hBridge19
theorem q11EdgeS004G034082P08LogP3_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P08LogP3 := by
  have hBridge1 : q11EdgeS004G034082P08LogP3 = N3.frac (107506287032583643657259832836762579099221678827425700298581889161) (56095835233986756693344854479400243776718862208053814153670199662629001) := rfl
  have hBridge2 : q11EdgeS004G034082P08LogP2 = N3.frac (22609410647082758482129483361347963223005041) (146539176243613852448631268424427253898926086001) := rfl
  have hBridge3 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt4 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge8 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge10 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge9.trans hBridge8
  have hInt11 : (146539176243613852448631268424427253898926086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56095835233986756693344854479400243776718862208053814153670199662629001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22609410647082758482129483361347963223005041 : Int) * (4754935398833801031321 : Int) * (56095835233986756693344854479400243776718862208053814153670199662629001 : Int) = (107506287032583643657259832836762579099221678827425700298581889161 : Int) * 146539176243613852448631268424427253898926086001 * 382804357660168038543001 := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogP2 * (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (107506287032583643657259832836762579099221678827425700298581889161) (56095835233986756693344854479400243776718862208053814153670199662629001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56095835233986756693344854479400243776718862208053814153670199662629001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56095835233986756693344854479400243776718862208053814153670199662629001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107506287032583643657259832836762579099221678827425700298581889161 : Int) * 56095835233986756693344854479400243776718862208053814153670199662629001 = (107506287032583643657259832836762579099221678827425700298581889161 : Int) * 56095835233986756693344854479400243776718862208053814153670199662629001 := rfl
  have hBridge19 : (q11EdgeS004G034082P08LogP2 * (q11EdgeS004G034082P08LogY ^ 2)) = q11EdgeS004G034082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 2 q11EdgeS004G034082P08LogP2 q11EdgeS004G034082P08LogP3 q11EdgeS004G034082P08LogP2_exact hBridge19
theorem q11EdgeS004G034082P08LogP4_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P08LogP4 := by
  have hBridge1 : q11EdgeS004G034082P08LogP4 = N3.frac (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681) (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001) := rfl
  have hBridge2 : q11EdgeS004G034082P08LogP3 = N3.frac (107506287032583643657259832836762579099221678827425700298581889161) (56095835233986756693344854479400243776718862208053814153670199662629001) := rfl
  have hBridge3 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt4 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge8 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge10 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge9.trans hBridge8
  have hInt11 : (56095835233986756693344854479400243776718862208053814153670199662629001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107506287032583643657259832836762579099221678827425700298581889161 : Int) * (4754935398833801031321 : Int) * (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 : Int) = (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681 : Int) * 56095835233986756693344854479400243776718862208053814153670199662629001 * 382804357660168038543001 := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogP3 * (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681) (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681 : Int) * 21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 = (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681 : Int) * 21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 := rfl
  have hBridge19 : (q11EdgeS004G034082P08LogP3 * (q11EdgeS004G034082P08LogY ^ 2)) = q11EdgeS004G034082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 3 q11EdgeS004G034082P08LogP3 q11EdgeS004G034082P08LogP4 q11EdgeS004G034082P08LogP3_exact hBridge19
theorem q11EdgeS004G034082P08LogP5_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P08LogP5 := by
  have hBridge1 : q11EdgeS004G034082P08LogP5 = N3.frac (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601) (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001) := rfl
  have hBridge2 : q11EdgeS004G034082P08LogP4 = N3.frac (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681) (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001) := rfl
  have hBridge3 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt4 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge8 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge10 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge9.trans hBridge8
  have hInt11 : (21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (511185449808419199622982649651704351948824814401264470559374772861809657894214311411681 : Int) * (4754935398833801031321 : Int) * (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 : Int) = (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601 : Int) * 21473730174156922459363725910364263174894235295292653660978573157994827006960478599077248172001 * 382804357660168038543001 := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogP4 * (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601) (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601 : Int) * 8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 = (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601 : Int) * 8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 := rfl
  have hBridge19 : (q11EdgeS004G034082P08LogP4 * (q11EdgeS004G034082P08LogY ^ 2)) = q11EdgeS004G034082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 4 q11EdgeS004G034082P08LogP4 q11EdgeS004G034082P08LogP5 q11EdgeS004G034082P08LogP4_exact hBridge19
theorem q11EdgeS004G034082P08LogP6_exact : (q11EdgeS004G034082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P08LogP6 := by
  have hBridge1 : q11EdgeS004G034082P08LogP6 = N3.frac (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921) (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001) := rfl
  have hBridge2 : q11EdgeS004G034082P08LogP5 = N3.frac (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601) (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001) := rfl
  have hBridge3 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hInt4 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge8 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge10 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge9.trans hBridge8
  have hInt11 : (8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2430653790662831725956697665683061701765797704597666693484230696907710232036596784096191419558095477206260601 : Int) * (4754935398833801031321 : Int) * (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 : Int) = (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921 : Int) * 8220237485885909048430420488654900115416068303760492852149045151284617194043675697230887339712630584283531538682715001 * 382804357660168038543001 := rfl
  have hBridge15 : (q11EdgeS004G034082P08LogP5 * (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921) (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921 : Int) * 3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 = (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921 : Int) * 3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 := rfl
  have hBridge19 : (q11EdgeS004G034082P08LogP5 * (q11EdgeS004G034082P08LogY ^ 2)) = q11EdgeS004G034082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08LogY ^ 2) 5 q11EdgeS004G034082P08LogP5 q11EdgeS004G034082P08LogP6 q11EdgeS004G034082P08LogP5_exact hBridge19
def q11EdgeS004G034082P08LogPositive : QI := ⟨((123052835029 : Rat) / 549755813888), ((123052835031 : Rat) / 549755813888)⟩
theorem q11EdgeS004G034082P08LogPositive_exact : logPos q11EdgeS004G034082P08LogArgument q11EdgeS004G034082P08LogK = q11EdgeS004G034082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P08LogArgument q11EdgeS004G034082P08LogK q11EdgeS004G034082P08LogDown q11EdgeS004G034082P08LogUp q11EdgeS004G034082P08LogY q11EdgeS004G034082P08LogH0 q11EdgeS004G034082P08LogP6 q11EdgeS004G034082P08LogPositive
    q11EdgeS004G034082P08LogDown_exact q11EdgeS004G034082P08LogUp_exact q11EdgeS004G034082P08LogY_exact q11EdgeS004G034082P08LogH0_exact q11EdgeS004G034082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P08LogDown = N3.frac (343833946555) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G034082P08LogUp = N3.frac (1375335786221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P08LogY = N3.frac (68956039611) (618711853499) := rfl
  have hBridge7 : q11EdgeS004G034082P08LogH0 = N3.frac (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092) (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385) := rfl
  have hBridge8 : q11EdgeS004G034082P08LogP6 = N3.frac (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921) (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (343833946555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343833946554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (618711853499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618711853498 rfl
  have hInt15 : (0 : Int) * 618711853499 ≤ (68956039611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68956039611 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68956039611 : Int) * (3177993594574184708311447689576346257850787951400350262693655958278326534789666012273902420297405886647752903153069970092 : Int) * (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) = (219141852190961755424354667807180964365010553704324095633577995817446447895748579095819627475576690720227025193963339653918537314212 : Int) * 618711853499 * 3164791432066074983645711888132136544435186296947789748077382383244577619706815143433891625789362774949159642392845275385 := rfl
  have hBridge21 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0) = N3.frac (219141852190961755424354667807180964365010553704324095633577995817446447895748579095819627475576690720227025193963339653918537314212) (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (219141852190961755424354667807180964365010553704324095633577995817446447895748579095819627475576690720227025193963339653918537314212 : Int) * (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) = (438283704381923510848709335614361928730021107408648191267155991634892895791497158191639254951153381440454050387926679307837074628424 : Int) * 1 * 1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) = N3.frac (438283704381923510848709335614361928730021107408648191267155991634892895791497158191639254951153381440454050387926679307837074628424) (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1946927027333158069153735028066614757019466394560142779367605944018328401415614159344024317483132391165554208523536027499792233315946406302584166948595499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68956039611 : Int) * (11557601751532262094107904279025332893778240728151792161951573487922044067369543037180682630635094078527521697876819934951689283921 : Int) * (1946927027333158069153735028066614757019466394560142779367605944018328401415614159344024317483132391165554208523536027499792233315946406302584166948595499 : Int) = (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * 618711853499 * 3146742730598590046059839417821457006298147238529414931608604390427986209263796083960573600950240990924387469351208114471890332759590966258001 := rfl
  have hBridge31 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) = N3.frac (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731) (1946927027333158069153735028066614757019466394560142779367605944018328401415614159344024317483132391165554208523536027499792233315946406302584166948595499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (618711853499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68956039611 : Int) * (68956039611 : Int) * (382804357660168038543001 : Int) = (4754935398833801031321 : Int) * 618711853499 * 618711853499 := rfl
  have hBridge36 : (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) = N3.frac (4754935398833801031321) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082P08LogY ^ 2) = (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogY) := pow_two q11EdgeS004G034082P08LogY
  have hBridge38 : (q11EdgeS004G034082P08LogY ^ 2) = N3.frac (4754935398833801031321) (382804357660168038543001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 382804357660168038543001 - (4754935398833801031321 : Int) * 1) * (382804357660168038543001 : Int) = (378049422261334237511680 : Int) * 1 * 382804357660168038543001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2)) = N3.frac (378049422261334237511680) (382804357660168038543001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1946927027333158069153735028066614757019466394560142779367605944018328401415614159344024317483132391165554208523536027499792233315946406302584166948595499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (382804357660168038543001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1922743623837446063570717606656163058951826576789524682263048928202404984596258642700180697527109941501741477298748274889089645933842457842248659050168320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (378049422261334237511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * 382804357660168038543001 * (1922743623837446063570717606656163058951826576789524682263048928202404984596258642700180697527109941501741477298748274889089645933842457842248659050168320 : Int) = (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * 1946927027333158069153735028066614757019466394560142779367605944018328401415614159344024317483132391165554208523536027499792233315946406302584166948595499 * (378049422261334237511680 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))) = N3.frac (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731) (1922743623837446063570717606656163058951826576789524682263048928202404984596258642700180697527109941501741477298748274889089645933842457842248659050168320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1922743623837446063570717606656163058951826576789524682263048928202404984596258642700180697527109941501741477298748274889089645933842457842248659050168320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * (961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 : Int) = (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * 1 * 1922743623837446063570717606656163058951826576789524682263048928202404984596258642700180697527109941501741477298748274889089645933842457842248659050168320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2)))) = N3.frac (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731) (961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G034082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G034082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G034082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1375335786221 : Int) * 274877906944 - (343833946555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G034082P08LogUp - q11EdgeS004G034082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1375335786220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343833946555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1375335786220 : Int) = (1 : Int) * 1099511627776 * (343833946555 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082P08LogUp - q11EdgeS004G034082P08LogDown) / q11EdgeS004G034082P08LogDown) = N3.frac (1) (1375335786220) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((438283704381923510848709335614361928730021107408648191267155991634892895791497158191639254951153381440454050387926679307837074628424 : Int) * 961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 - (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * 1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115) * (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) = (301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999 : Int) * 1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 * 961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) = N3.frac (301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999) (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999 : Int) * 1 + (0 : Int) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824) * (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) = (301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999 : Int) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogK : Rat) * L2.lo)) = N3.frac (301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999) (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6729602683431061222497511623296570706331393018763336387920671248708417446086905249450632441344884795256095170545618962111813760768448602447870306675589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((438283704381923510848709335614361928730021107408648191267155991634892895791497158191639254951153381440454050387926679307837074628424 : Int) * 961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 + (796966444186821644905738457172667251495833623100328463140172028496929900789621762246800397242093229365655330752455970033243129633420701394731 : Int) * 1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115) * (6729602683431061222497511623296570706331393018763336387920671248708417446086905249450632441344884795256095170545618962111813760768448602447870306675589120 : Int) = (1506299102079611385318488087270384175962149283826875592643566778573776431720780586279392837872707461529015528504029944568422349833852440611918662167581229 : Int) * 1958093972871355796169354514649573142434447087857933201464307526017422580530177146356144627366831151446908567837325315829778430822115 * 961371811918723031785358803328081529475913288394762341131524464101202492298129321350090348763554970750870738649374137444544822966921228921124329525084160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) = N3.frac (1506299102079611385318488087270384175962149283826875592643566778573776431720780586279392837872707461529015528504029944568422349833852440611918662167581229) (6729602683431061222497511623296570706331393018763336387920671248708417446086905249450632441344884795256095170545618962111813760768448602447870306675589120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6729602683431061222497511623296570706331393018763336387920671248708417446086905249450632441344884795256095170545618962111813760768448602447870306675589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1375335786220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1506299102079611385318488087270384175962149283826875592643566778573776431720780586279392837872707461529015528504029944568422349833852440611918662167581229 : Int) * 1375335786220 + (1 : Int) * 6729602683431061222497511623296570706331393018763336387920671248708417446086905249450632441344884795256095170545618962111813760768448602447870306675589120) * (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) = (301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185 : Int) * 6729602683431061222497511623296570706331393018763336387920671248708417446086905249450632441344884795256095170545618962111813760768448602447870306675589120 * 1375335786220 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogUp - q11EdgeS004G034082P08LogDown) / q11EdgeS004G034082P08LogDown)) = N3.frac (301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185) (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185 : Int) * 1 + (0 : Int) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824) * (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Int) = (301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185 : Int) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogUp - q11EdgeS004G034082P08LogDown) / q11EdgeS004G034082P08LogDown)) + ((q11EdgeS004G034082P08LogK : Rat) * L2.hi)) = N3.frac (301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185) (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (246105670058 : Int) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 ≤ (301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579338037526524372149131305188791377455451440292598226388726405138990215217722472765344510647895415156845473730040775831956122299144644210029274104594432 rfl
  have hInt114 : (301259820413690771019974516848340767512346388461186784384032436017962804664364713533667626640250451193525244658582153987577593250677407359410154469610999 : Int) * 1099511627776 < ((246105670058 : Int)+1) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766582499159687872350371019470522763810827163460069051195407844602693273999658577124781977621081543894373560379083016590406629854545076279544787230523391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogK : Rat) * L2.lo))) = N3.frac (246105670058) 1099511627776 := root129_rdn_cert (246105670058 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((246105670062 : Int)-1) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 < (301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71138888646569117653432781486439926790567647115725273138158733211328114265656607506068678957573485312560700395897204003951276169875812394430271424823295 rfl
  have hInt118 : (301259820416900889377993144361390571305052387039948605081870273450835784396290691697721655537850437381373915462623413830532587456760512205386750012402185 : Int) * 1099511627776 ≤ (246105670062 : Int) * 1345920536686212244499502324659314141266278603752667277584134249741683489217381049890126488268976959051219034109123792422362752153689720489574061335117824 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274781648039643126846069543172874214475710956636942004445975516530355374951724442384057809311403473738658333713226588418411475983813908095143789910294528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogUp - q11EdgeS004G034082P08LogDown) / q11EdgeS004G034082P08LogDown)) + ((q11EdgeS004G034082P08LogK : Rat) * L2.hi))) = N3.frac (246105670062) 1099511627776 := root129_rup_cert (246105670062 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082P08LogPositive.lo = N3.frac (123052835029) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G034082P08LogPositive.hi = N3.frac (123052835031) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (246105670058 : Int) * 549755813888 = (123052835029 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogK : Rat) * L2.lo))) = q11EdgeS004G034082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (246105670062 : Int) * 549755813888 = (123052835031 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P08LogY * q11EdgeS004G034082P08LogP6) / ((1 : Rat) - (q11EdgeS004G034082P08LogY ^ 2))))) + ((q11EdgeS004G034082P08LogUp - q11EdgeS004G034082P08LogDown) / q11EdgeS004G034082P08LogDown)) + ((q11EdgeS004G034082P08LogK : Rat) * L2.hi))) = q11EdgeS004G034082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082P08LogValue : QI := ⟨((123052835029 : Rat) / 549755813888), ((123052835031 : Rat) / 549755813888)⟩
theorem q11EdgeS004G034082P08LogValue_exact : logI q11EdgeS004G034082P08LogArgument = q11EdgeS004G034082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P08LogArgument q11EdgeS004G034082P08LogK q11EdgeS004G034082P08LogPositive q11EdgeS004G034082P08LogValue q11EdgeS004G034082P08LogK_exact q11EdgeS004G034082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P08LogArgument = N3.frac (88531915395185210513130646837274514833521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (88531915395185210513130646837274514833521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88531915395185210513130646837274514833520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P08LogPositive.lo = N3.frac (123052835029) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G034082P08LogPositive.hi = N3.frac (123052835031) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G034082P08LogValue.lo = N3.frac (123052835029) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G034082P08LogValue.hi = N3.frac (123052835031) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (123052835029 : Int) * 549755813888 = (123052835029 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G034082P08LogPositive.lo = q11EdgeS004G034082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123052835031 : Int) * 549755813888 = (123052835031 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G034082P08LogPositive.hi = q11EdgeS004G034082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P08AtanMagnitude : Rat := ((138812050689284344039 : Rat) / 263178893490000000000)
def q11EdgeS004G034082P08AtanReduced : Rat := ((138812050689284344039 : Rat) / 263178893490000000000)
def q11EdgeS004G034082P08AtanRatio : Rat := ((14445207888568688078 : Rat) / 665169837669284344039)
def q11EdgeS004G034082P08AtanDown : Rat := ((11938811067 : Rat) / 549755813888)
def q11EdgeS004G034082P08AtanUp : Rat := ((23877622135 : Rat) / 1099511627776)
def q11EdgeS004G034082P08AtanIndex : Nat := 2
theorem q11EdgeS004G034082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P08AtanArgument = q11EdgeS004G034082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P08AtanArgument = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt5 : (0 : Int) * 263178893490000000000 ≤ (138812050689284344039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138812050689284344039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P08AtanMagnitude = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138812050689284344039 : Int) * 263178893490000000000 = (138812050689284344039 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P08AtanArgument = q11EdgeS004G034082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P08AtanMagnitude = q11EdgeS004G034082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P08AtanMagnitude = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (138812050689284344039 : Int) * 1 ≤ (1 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124366842800715655961 rfl
  have hBridge6 : q11EdgeS004G034082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P08AtanReduced = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hInt8 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138812050689284344039 : Int) * 263178893490000000000 = (138812050689284344039 : Int) * 263178893490000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P08AtanMagnitude = q11EdgeS004G034082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P08AtanIndex_exact : atIdx q11EdgeS004G034082P08AtanReduced = q11EdgeS004G034082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P08AtanReduced = N3.frac (138812050689284344039) (263178893490000000000) := rfl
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
  have hInt12 : (1 : Int) * 263178893490000000000 ≤ (138812050689284344039 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 847317512024274752312 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt24 : (3 : Int) * 263178893490000000000 ≤ (138812050689284344039 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320959725044274752312 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (138812050689284344039 : Int) * 8 < (5 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205398061935725247687 rfl
  have hBridge37 : q11EdgeS004G034082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G034082P08AtanIndex]
theorem q11EdgeS004G034082P08AtanRatio_exact : (q11EdgeS004G034082P08AtanReduced - (q11EdgeS004G034082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P08AtanReduced * ((q11EdgeS004G034082P08AtanIndex : Rat) / 4)) = q11EdgeS004G034082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P08AtanReduced = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G034082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G034082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((138812050689284344039 : Int) * 2 - (1 : Int) * 263178893490000000000) * (263178893490000000000 : Int) = (7222603944284344039 : Int) * 263178893490000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G034082P08AtanReduced - ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (7222603944284344039) (263178893490000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (526357786980000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138812050689284344039 : Int) * (1 : Int) * (526357786980000000000 : Int) = (138812050689284344039 : Int) * 263178893490000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G034082P08AtanReduced * ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (138812050689284344039) (526357786980000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (526357786980000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (526357786980000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 526357786980000000000 + (138812050689284344039 : Int) * 1) * (526357786980000000000 : Int) = (665169837669284344039 : Int) * 1 * 526357786980000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P08AtanReduced * ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (665169837669284344039) (526357786980000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (263178893490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (526357786980000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (665169837669284344039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (665169837669284344039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7222603944284344039 : Int) * 526357786980000000000 * (665169837669284344039 : Int) = (14445207888568688078 : Int) * 263178893490000000000 * (665169837669284344039 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P08AtanReduced - ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P08AtanReduced * ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14445207888568688078) (665169837669284344039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P08AtanRatio = N3.frac (14445207888568688078) (665169837669284344039) := rfl
  have hInt35 : (665169837669284344039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (665169837669284344039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14445207888568688078 : Int) * 665169837669284344039 = (14445207888568688078 : Int) * 665169837669284344039 := rfl
  have hBridge38 : ((q11EdgeS004G034082P08AtanReduced - ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P08AtanReduced * ((q11EdgeS004G034082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P08AtanDown_exact : rdn q11EdgeS004G034082P08AtanRatio = q11EdgeS004G034082P08AtanDown := by
  have hBridge1 : q11EdgeS004G034082P08AtanRatio = N3.frac (14445207888568688078) (665169837669284344039) := rfl
  have hInt2 : 0 < (665169837669284344039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23877622134 : Int) * 665169837669284344039 ≤ (14445207888568688078 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321583426261287495302 rfl
  have hInt4 : (14445207888568688078 : Int) * 1099511627776 < ((23877622134 : Int)+1) * 665169837669284344039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343586411407996848736 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P08AtanRatio) = N3.frac (23877622134) 1099511627776 := root129_rdn_cert (23877622134 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23877622134 : Int) * 549755813888 = (11938811067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P08AtanRatio) = q11EdgeS004G034082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P08AtanUp_exact : rup q11EdgeS004G034082P08AtanRatio = q11EdgeS004G034082P08AtanUp := by
  have hBridge1 : q11EdgeS004G034082P08AtanRatio = N3.frac (14445207888568688078) (665169837669284344039) := rfl
  have hInt2 : 0 < (665169837669284344039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23877622135 : Int)-1) * 665169837669284344039 < (14445207888568688078 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321583426261287495301 rfl
  have hInt4 : (14445207888568688078 : Int) * 1099511627776 ≤ (23877622135 : Int) * 665169837669284344039 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343586411407996848737 rfl
  have hBridge5 : (rup q11EdgeS004G034082P08AtanRatio) = N3.frac (23877622135) 1099511627776 := root129_rup_cert (23877622135 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P08AtanUp = N3.frac (23877622135) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23877622135 : Int) * 1099511627776 = (23877622135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P08AtanRatio) = q11EdgeS004G034082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P08AtanH0 : Rat := ((970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G034082P08AtanH1 : Rat := ((3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G034082P08AtanH2 : Rat := ((2125022053042077924287153827085205966589191410466357301162393423805229893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G034082P08AtanH3 : Rat := ((1004413956319814254915085492077649000517527887895 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G034082P08AtanH4 : Rat := ((3323263187052988535335583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G034082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P08AtanP1 : Rat := ((142535209693521678489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G034082P08AtanP2 : Rat := ((20316286002376196259893156936199885323121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G034082P08AtanP3 : Rat := ((2895786085542250399559404914151436590505521421789192040044169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G034082P08AtanP4 : Rat := ((412751476930346965621885720182971474206251164886740218830218198776911186577180641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G034082P08AtanP5 : Rat := ((58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G034082P08AtanP6 : Rat := ((8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G034082P08AtanH6_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 6 0 = q11EdgeS004G034082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P08AtanH5_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 5 1 = q11EdgeS004G034082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-142535209693521678489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH6)) = q11EdgeS004G034082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P08AtanDown ^ 2) 5 0 q11EdgeS004G034082P08AtanH6 q11EdgeS004G034082P08AtanH5 q11EdgeS004G034082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d60f867064786031 : q11EdgeS004G034082P08AtanH4 = N3.frac (3323263187052988535335583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanH4_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 4 2 = q11EdgeS004G034082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH4 = N3.frac (3323263187052988535335583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d60f867064786031
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142535209693521678489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-142535209693521678489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH5) = N3.frac (-142535209693521678489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-142535209693521678489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323263187052988535335583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH5)) = N3.frac (3323263187052988535335583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323263187052988535335583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323263187052988535335583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH5)) = q11EdgeS004G034082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P08AtanDown ^ 2) 4 1 q11EdgeS004G034082P08AtanH5 q11EdgeS004G034082P08AtanH4 q11EdgeS004G034082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65582b8ff35f9208 : q11EdgeS004G034082P08AtanH3 = N3.frac (1004413956319814254915085492077649000517527887895) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanH3_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 3 3 = q11EdgeS004G034082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH3 = N3.frac (1004413956319814254915085492077649000517527887895) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65582b8ff35f9208
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P08AtanH4 = N3.frac (3323263187052988535335583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d60f867064786031
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142535209693521678489 : Int) * (3323263187052988535335583 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-52631335025928764278261487827939356560819343 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH4) = N3.frac (-52631335025928764278261487827939356560819343) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-52631335025928764278261487827939356560819343 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004413956319814254915085492077649000517527887895 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH4)) = N3.frac (1004413956319814254915085492077649000517527887895) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004413956319814254915085492077649000517527887895 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004413956319814254915085492077649000517527887895 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH4)) = q11EdgeS004G034082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P08AtanDown ^ 2) 3 2 q11EdgeS004G034082P08AtanH4 q11EdgeS004G034082P08AtanH3 q11EdgeS004G034082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e75a82a612153e0 : q11EdgeS004G034082P08AtanH2 = N3.frac (2125022053042077924287153827085205966589191410466357301162393423805229893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanH2_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 2 4 = q11EdgeS004G034082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH2 = N3.frac (2125022053042077924287153827085205966589191410466357301162393423805229893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e75a82a612153e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P08AtanH3 = N3.frac (1004413956319814254915085492077649000517527887895) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65582b8ff35f9208
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-142535209693521678489 : Int) * (1004413956319814254915085492077649000517527887895 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-143164353883144448550195699223574553150030592424351565532807424990655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH3) = N3.frac (-143164353883144448550195699223574553150030592424351565532807424990655) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-143164353883144448550195699223574553150030592424351565532807424990655 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125022053042077924287153827085205966589191410466357301162393423805229893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH3)) = N3.frac (2125022053042077924287153827085205966589191410466357301162393423805229893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125022053042077924287153827085205966589191410466357301162393423805229893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125022053042077924287153827085205966589191410466357301162393423805229893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH3)) = q11EdgeS004G034082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P08AtanDown ^ 2) 2 3 q11EdgeS004G034082P08AtanH3 q11EdgeS004G034082P08AtanH2 q11EdgeS004G034082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfdb1b2c40dfe8b3 : q11EdgeS004G034082P08AtanH1 = N3.frac (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanH1_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 1 5 = q11EdgeS004G034082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH1 = N3.frac (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfdb1b2c40dfe8b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P08AtanH2 = N3.frac (2125022053042077924287153827085205966589191410466357301162393423805229893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e75a82a612153e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-142535209693521678489 : Int) * (2125022053042077924287153827085205966589191410466357301162393423805229893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-302890463933710523784438317354699674236509527201040706701787167370047176133781201809877871677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH2) = N3.frac (-302890463933710523784438317354699674236509527201040706701787167370047176133781201809877871677) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-302890463933710523784438317354699674236509527201040706701787167370047176133781201809877871677 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH2)) = N3.frac (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH2)) = q11EdgeS004G034082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P08AtanDown ^ 2) 1 4 q11EdgeS004G034082P08AtanH2 q11EdgeS004G034082P08AtanH1 q11EdgeS004G034082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c6799db789c00231 : q11EdgeS004G034082P08AtanH0 = N3.frac (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanH0_exact : hsum (-q11EdgeS004G034082P08AtanDown ^ 2) 0 6 = q11EdgeS004G034082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge8 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (-142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P08AtanH0 = N3.frac (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c6799db789c00231
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P08AtanH1 = N3.frac (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfdb1b2c40dfe8b3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-142535209693521678489 : Int) * (3211415581848630047030534797841988885829014069493831707683062681511774992946390108577540692441929 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-152579931123945804922189192844665379350671361920488216798930300537942704232943553682503019665766015869395638746988427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH1) = N3.frac (-152579931123945804922189192844665379350671361920488216798930300537942704232943553682503019665766015869395638746988427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-152579931123945804922189192844665379350671361920488216798930300537942704232943553682503019665766015869395638746988427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH1)) = N3.frac (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P08AtanDown ^ 2)) * q11EdgeS004G034082P08AtanH1)) = q11EdgeS004G034082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P08AtanDown ^ 2) 0 5 q11EdgeS004G034082P08AtanH1 q11EdgeS004G034082P08AtanH0 q11EdgeS004G034082P08AtanH1_exact hBridge33
theorem q11EdgeS004G034082P08AtanP0_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41fc2bc98b36d264 : q11EdgeS004G034082P08AtanP1 = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanP1_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP1 = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_41fc2bc98b36d264
  have hBridge2 : q11EdgeS004G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge10 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (142535209693521678489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08AtanP0 * (q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142535209693521678489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (142535209693521678489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P08AtanP0 * (q11EdgeS004G034082P08AtanDown ^ 2)) = q11EdgeS004G034082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08AtanDown ^ 2) 0 q11EdgeS004G034082P08AtanP0 q11EdgeS004G034082P08AtanP1 q11EdgeS004G034082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70b19faed67aacdc : q11EdgeS004G034082P08AtanP2 = N3.frac (20316286002376196259893156936199885323121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanP2_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP2 = N3.frac (20316286002376196259893156936199885323121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70b19faed67aacdc
  have hBridge2 : q11EdgeS004G034082P08AtanP1 = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_41fc2bc98b36d264
  have hBridge3 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge10 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142535209693521678489 : Int) * (142535209693521678489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20316286002376196259893156936199885323121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08AtanP1 * (q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (20316286002376196259893156936199885323121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20316286002376196259893156936199885323121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20316286002376196259893156936199885323121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P08AtanP1 * (q11EdgeS004G034082P08AtanDown ^ 2)) = q11EdgeS004G034082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08AtanDown ^ 2) 1 q11EdgeS004G034082P08AtanP1 q11EdgeS004G034082P08AtanP2 q11EdgeS004G034082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b21ffc5f8beeb8b8 : q11EdgeS004G034082P08AtanP3 = N3.frac (2895786085542250399559404914151436590505521421789192040044169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanP3_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP3 = N3.frac (2895786085542250399559404914151436590505521421789192040044169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b21ffc5f8beeb8b8
  have hBridge2 : q11EdgeS004G034082P08AtanP2 = N3.frac (20316286002376196259893156936199885323121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70b19faed67aacdc
  have hBridge3 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge10 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20316286002376196259893156936199885323121 : Int) * (142535209693521678489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2895786085542250399559404914151436590505521421789192040044169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08AtanP2 * (q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (2895786085542250399559404914151436590505521421789192040044169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2895786085542250399559404914151436590505521421789192040044169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2895786085542250399559404914151436590505521421789192040044169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P08AtanP2 * (q11EdgeS004G034082P08AtanDown ^ 2)) = q11EdgeS004G034082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08AtanDown ^ 2) 2 q11EdgeS004G034082P08AtanP2 q11EdgeS004G034082P08AtanP3 q11EdgeS004G034082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d6e0479fe4958f58 : q11EdgeS004G034082P08AtanP4 = N3.frac (412751476930346965621885720182971474206251164886740218830218198776911186577180641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanP4_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP4 = N3.frac (412751476930346965621885720182971474206251164886740218830218198776911186577180641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6e0479fe4958f58
  have hBridge2 : q11EdgeS004G034082P08AtanP3 = N3.frac (2895786085542250399559404914151436590505521421789192040044169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b21ffc5f8beeb8b8
  have hBridge3 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge10 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2895786085542250399559404914151436590505521421789192040044169 : Int) * (142535209693521678489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (412751476930346965621885720182971474206251164886740218830218198776911186577180641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08AtanP3 * (q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (412751476930346965621885720182971474206251164886740218830218198776911186577180641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412751476930346965621885720182971474206251164886740218830218198776911186577180641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (412751476930346965621885720182971474206251164886740218830218198776911186577180641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P08AtanP3 * (q11EdgeS004G034082P08AtanDown ^ 2)) = q11EdgeS004G034082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08AtanDown ^ 2) 3 q11EdgeS004G034082P08AtanP3 q11EdgeS004G034082P08AtanP4 q11EdgeS004G034082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4812086f694b091f : q11EdgeS004G034082P08AtanP5 = N3.frac (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanP5_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP5 = N3.frac (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4812086f694b091f
  have hBridge2 : q11EdgeS004G034082P08AtanP4 = N3.frac (412751476930346965621885720182971474206251164886740218830218198776911186577180641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6e0479fe4958f58
  have hBridge3 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge10 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (412751476930346965621885720182971474206251164886740218830218198776911186577180641 : Int) * (142535209693521678489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08AtanP4 * (q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P08AtanP4 * (q11EdgeS004G034082P08AtanDown ^ 2)) = q11EdgeS004G034082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08AtanDown ^ 2) 4 q11EdgeS004G034082P08AtanP4 q11EdgeS004G034082P08AtanP5 q11EdgeS004G034082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b54f33c99a933f3 : q11EdgeS004G034082P08AtanP6 = N3.frac (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanP6_exact : (q11EdgeS004G034082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P08AtanP6 = N3.frac (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b54f33c99a933f3
  have hBridge2 : q11EdgeS004G034082P08AtanP5 = N3.frac (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4812086f694b091f
  have hBridge3 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11938811067 : Int) * (11938811067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142535209693521678489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P08AtanDown ^ 2) = (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanDown) := pow_two q11EdgeS004G034082P08AtanDown
  have hBridge10 : (q11EdgeS004G034082P08AtanDown ^ 2) = N3.frac (142535209693521678489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58831618315577780266979285039633521691661079880751055268234462621106669683094130269575933891676931449 : Int) * (142535209693521678489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P08AtanP5 * (q11EdgeS004G034082P08AtanDown ^ 2)) = N3.frac (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P08AtanP5 * (q11EdgeS004G034082P08AtanDown ^ 2)) = q11EdgeS004G034082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P08AtanDown ^ 2) 5 q11EdgeS004G034082P08AtanP5 q11EdgeS004G034082P08AtanP6 q11EdgeS004G034082P08AtanP5_exact hBridge19
def q11EdgeS004G034082P08AtanSeries : QI := ⟨((45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917 : Rat) / (5005 * 2 ^ 507)), ((45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G034082P08AtanShifted : QI := ⟨((97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Rat) / (477313995361328125 * 2 ^ 507)), ((19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G034082P08AtanPositive : QI := ⟨((97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Rat) / (477313995361328125 * 2 ^ 507)), ((19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G034082P08AtanValue : QI := ⟨((533659806845 : Rat) / 1099511627776), ((533659806847 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fcfb49e153971cc6 : q11EdgeS004G034082P08AtanSeries.lo = N3.frac (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b3defcdb3ffc727 : q11EdgeS004G034082P08AtanSeries.hi = N3.frac (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanSeries_exact : atser q11EdgeS004G034082P08AtanRatio = q11EdgeS004G034082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P08AtanRatio q11EdgeS004G034082P08AtanDown q11EdgeS004G034082P08AtanUp q11EdgeS004G034082P08AtanH0 q11EdgeS004G034082P08AtanP6 q11EdgeS004G034082P08AtanSeries
    q11EdgeS004G034082P08AtanDown_exact q11EdgeS004G034082P08AtanUp_exact q11EdgeS004G034082P08AtanH0_exact q11EdgeS004G034082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P08AtanDown = N3.frac (11938811067) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082P08AtanUp = N3.frac (23877622135) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P08AtanH0 = N3.frac (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c6799db789c00231
  have hBridge7 : q11EdgeS004G034082P08AtanP6 = N3.frac (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b54f33c99a933f3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11938811067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11938811067 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11938811067 : Int) * (970712852748036021985633358874693978777814104262348117681447019180076641745458325911565017500698555373605918042412957813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (11589157349267393821796734859937579140070830162036013578781878053161260276378872058380285294227388593125318654021454796122048516471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanH0) = N3.frac (11589157349267393821796734859937579140070830162036013578781878053161260276378872058380285294227388593125318654021454796122048516471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11938811067 : Int) * (8385577053220109548553665258383033600206752430999529573041130002286097615158613621979563010160278507357375246431470900561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) = N3.frac (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) / (13 : Rat)) = N3.frac (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11589157349267393821796734859937579140070830162036013578781878053161260276378872058380285294227388593125318654021454796122048516471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanH0) - ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) / (13 : Rat))) = N3.frac (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11589157349267393821796734859937579140070830162036013578781878053161260276378872058380285294227388593125318654021454796122048516471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (100113820126165491865224872630196776071181229411346337538417227717478997508097963270466561313525366487440472516167897044706123308587 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45533902528094458865215562270319824892102410542158914359382118523823359292433738247212069544552261198844571695408878548088279131482686121957996396368436907 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanH0) + ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) / (13 : Rat))) = N3.frac (45533902528094458865215562270319824892102410542158914359382118523823359292433738247212069544552261198844571695408878548088279131482686121957996396368436907) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23877622135 : Int) * 549755813888 - (11938811067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G034082P08AtanUp - q11EdgeS004G034082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((45533902528094458865215562270319824892102410542158914359382118523823359292433738247212069544552261198844571695408878548088279131482686121957996396368436907 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanH0) + ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P08AtanUp - q11EdgeS004G034082P08AtanDown)) = N3.frac (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082P08AtanSeries.lo = N3.frac (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcfb49e153971cc6
  have hBridge52 : q11EdgeS004G034082P08AtanSeries.hi = N3.frac (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b3defcdb3ffc727
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanH0) - ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) / (13 : Rat))) = q11EdgeS004G034082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanH0) + ((q11EdgeS004G034082P08AtanDown * q11EdgeS004G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P08AtanUp - q11EdgeS004G034082P08AtanDown)) = q11EdgeS004G034082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bd94e89ae1908910 : q11EdgeS004G034082P08AtanShifted.lo = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae65537a51e2dd0c : q11EdgeS004G034082P08AtanShifted.hi = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanShifted_exact : atanS q11EdgeS004G034082P08AtanReduced = q11EdgeS004G034082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P08AtanReduced q11EdgeS004G034082P08AtanRatio q11EdgeS004G034082P08AtanIndex q11EdgeS004G034082P08AtanSeries q11EdgeS004G034082P08AtanShifted
    q11EdgeS004G034082P08AtanIndex_exact q11EdgeS004G034082P08AtanRatio_exact q11EdgeS004G034082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P08AtanSeries.lo = N3.frac (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcfb49e153971cc6
  have hBridge9 : q11EdgeS004G034082P08AtanSeries.hi = N3.frac (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b3defcdb3ffc727
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (45533902528094458865138474628822677463366187390233662841807308977176622612529156981869610716471025767126312443197464015892949967645236841233572681420824917 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G034082P08AtanSeries.lo) = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (45533902530001728334738455473208605914455291079301459977550841742823613269841573397699487382528595677095643145073787458032449071374253152997405315796901547 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G034082P08AtanSeries.hi) = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P08AtanShifted.lo = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd94e89ae1908910
  have hBridge21 : q11EdgeS004G034082P08AtanShifted.hi = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae65537a51e2dd0c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G034082P08AtanSeries.lo) = q11EdgeS004G034082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G034082P08AtanSeries.hi) = q11EdgeS004G034082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2b2dd2795a365ac0 : q11EdgeS004G034082P08AtanPositive.lo = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e5749ad741b71f8 : q11EdgeS004G034082P08AtanPositive.hi = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P08AtanPositive_exact : atanP q11EdgeS004G034082P08AtanMagnitude = q11EdgeS004G034082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P08AtanMagnitude q11EdgeS004G034082P08AtanReduced q11EdgeS004G034082P08AtanShifted q11EdgeS004G034082P08AtanPositive
    q11EdgeS004G034082P08AtanReduced_exact q11EdgeS004G034082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P08AtanMagnitude = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hInt5 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (138812050689284344039 : Int) * 1 ≤ (1 : Int) * 263178893490000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124366842800715655961 rfl
  have hBridge8 : q11EdgeS004G034082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P08AtanShifted.lo = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd94e89ae1908910
  have hBridge10 : q11EdgeS004G034082P08AtanShifted.hi = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae65537a51e2dd0c
  have hBridge11 : q11EdgeS004G034082P08AtanPositive.lo = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b2dd2795a365ac0
  have hBridge12 : q11EdgeS004G034082P08AtanPositive.hi = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e5749ad741b71f8
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G034082P08AtanShifted.lo = q11EdgeS004G034082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G034082P08AtanShifted.hi = q11EdgeS004G034082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G034082P08AtanValue_exact : atanI q11EdgeS004G034082P08AtanArgument = q11EdgeS004G034082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P08AtanArgument q11EdgeS004G034082P08AtanMagnitude q11EdgeS004G034082P08AtanPositive q11EdgeS004G034082P08AtanValue
    q11EdgeS004G034082P08AtanMagnitude_exact q11EdgeS004G034082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P08AtanArgument = N3.frac (138812050689284344039) (263178893490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263178893490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263178893489999999999 rfl
  have hInt7 : (0 : Int) * 263178893490000000000 ≤ (138812050689284344039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138812050689284344039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P08AtanPositive.lo = N3.frac (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b2dd2795a365ac0
  have hBridge10 : q11EdgeS004G034082P08AtanPositive.hi = N3.frac (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e5749ad741b71f8
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (533659806845 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63888545157266428264964280172266626529988496186152207720176675830289205143760237840320210656520771192749554121426638621955650769647657509304808421862913274799156044496896 rfl
  have hInt13 : (97068124457126816711948464904317357875085291632077973477182600308309444203357331911162882376230317702282339409369251712915423621921454107557972759430507629080187064823621 : Int) * 1099511627776 < ((533659806845 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136103153970177298046266364757202779681489695225536504088464355631150609931989226847067079530138778447633598393935155267218328344270267200557365413401086725200843955503103 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P08AtanPositive.lo) = N3.frac (533659806845) 1099511627776 := root129_rdn_cert (533659806845 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((533659806847 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12777709077048570398263851357203653140296187450195821754566378158155055831432993580464976344610228593420177375516868279689857462556416232280490191818256909804030711037951 rfl
  have hInt17 : (19413624891461741620582156775637117219752286932381083706373631006906182429005492570089002405677167449315906756191477117969449530541374264116711922064507910249892171950527 : Int) * 1099511627776 ≤ (533659806847 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27220630748440174863982277628690228101999450832141920607161828134132907183716899357012481692721681334656453127555490498144938360227168709691944575234543090195969288962048 rfl
  have hBridge18 : (rup q11EdgeS004G034082P08AtanPositive.hi) = N3.frac (533659806847) 1099511627776 := root129_rup_cert (533659806847 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P08AtanValue.lo = N3.frac (533659806845) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P08AtanValue.hi = N3.frac (533659806847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (533659806845 : Int) * 1099511627776 = (533659806845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P08AtanPositive.lo) = q11EdgeS004G034082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (533659806847 : Int) * 1099511627776 = (533659806847 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P08AtanPositive.hi) = q11EdgeS004G034082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P08 : EV := ⟨⟨((18432440987 : Rat) / 1099511627776), ((18432440991 : Rat) / 1099511627776)⟩, ⟨((123052835029 : Rat) / 1099511627776), ((123052835031 : Rat) / 1099511627776)⟩, ⟨((533659806845 : Rat) / 1099511627776), ((533659806847 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082P08AtU_exact : edge q11EdgeS004G034082P08U q11EdgeS004G034082Y = q11EdgeS004G034082P08 := by
  refine q11Edge082_exact q11EdgeS004G034082P08U q11EdgeS004G034082Y q11EdgeS004G034082P08LogArgument q11EdgeS004G034082P08AtanArgument q11EdgeS004G034082P08LogValue q11EdgeS004G034082P08AtanValue q11EdgeS004G034082P08
    q11EdgeS004G034082P08LogArgument_exact q11EdgeS004G034082P08AtanArgument_exact q11EdgeS004G034082P08LogValue_exact q11EdgeS004G034082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P08U = N3.frac (138812050689284344039) (266039101064644805000) := rfl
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
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (138812050689284344039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138812050689284344039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P08LogValue.lo = N3.frac (123052835029) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G034082P08LogValue.hi = N3.frac (123052835031) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (123052835029 : Int) * (1099511627776 : Int) = (123052835029 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) = N3.frac (123052835029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (123052835031 : Int) * (1099511627776 : Int) = (123052835031 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) = N3.frac (123052835031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P08AtanValue.lo = N3.frac (533659806845) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P08AtanValue.hi = N3.frac (533659806847) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((123052835029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-976458792747 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) - (1 : Rat)) = N3.frac (-976458792747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138812050689284344039 : Int) * (-976458792747 : Int) * (292513085063651384148812103680000 : Int) = (-135544247434793959789729745885133 : Int) * 266039101064644805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) - (1 : Rat))) = N3.frac (-135544247434793959789729745885133) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (533659806845 : Int) * (457051695411955287732518912 : Int) = (219449996039928481154765625 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.lo) = N3.frac (219449996039928481154765625) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-135544247434793959789729745885133 : Int) * 457051695411955287732518912 + (219449996039928481154765625 : Int) * 292513085063651384148812103680000) * (292513085063651384148812103680000 : Int) = (4903750030760268149320254114867 : Int) * 292513085063651384148812103680000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.lo)) = N3.frac (4903750030760268149320254114867) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((123052835031 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-976458792745 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) - (1 : Rat)) = N3.frac (-976458792745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138812050689284344039 : Int) * (-976458792745 : Int) * (58502617012730276829762420736000 : Int) = (-27108849486903267137670235439411 : Int) * 266039101064644805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) - (1 : Rat))) = N3.frac (-27108849486903267137670235439411) (58502617012730276829762420736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (533659806847 : Int) * (457051695411955287732518912 : Int) = (219449996040750915196921875 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.hi) = N3.frac (219449996040750915196921875) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-27108849486903267137670235439411 : Int) * 457051695411955287732518912 + (219449996040750915196921875 : Int) * 58502617012730276829762420736000) * (58502617012730276829762420736000 : Int) = (980750006312850007535764560589 : Int) * 58502617012730276829762420736000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.hi)) = N3.frac (980750006312850007535764560589) (58502617012730276829762420736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (292513085063651384148812103680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (18432440987 : Int) * 292513085063651384148812103680000 ≤ (4903750030760268149320254114867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166767226621513302530451719585792 rfl
  have hInt80 : (4903750030760268149320254114867 : Int) * 1099511627776 < ((18432440987 : Int)+1) * 292513085063651384148812103680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125745858442138081618360384094207 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.lo))) = N3.frac (18432440987) 1099511627776 := root129_rdn_cert (18432440987 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (58502617012730276829762420736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((18432440991 : Int)-1) * 58502617012730276829762420736000 < (980750006312850007535764560589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34643081240422262614032398680063 rfl
  have hInt84 : (980750006312850007535764560589 : Int) * 1099511627776 ≤ (18432440991 : Int) * 58502617012730276829762420736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23859535772308014215730022055936 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.hi))) = N3.frac (18432440991) 1099511627776 := root129_rup_cert (18432440991 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P08.g.lo = N3.frac (18432440987) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18432440987 : Int) * 1099511627776 = (18432440987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.lo))) = q11EdgeS004G034082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P08.g.hi = N3.frac (18432440991) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18432440991 : Int) * 1099511627776 = (18432440991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P08AtanValue.hi))) = q11EdgeS004G034082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P08.l.lo = N3.frac (123052835029) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (123052835029 : Int) * 1099511627776 = (123052835029 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.lo) = q11EdgeS004G034082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P08.l.hi = N3.frac (123052835031) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (123052835031 : Int) * 1099511627776 = (123052835031 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P08LogValue.hi) = q11EdgeS004G034082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P08.a.lo = N3.frac (533659806845) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (533659806845 : Int) * 1099511627776 = (533659806845 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P08AtanValue.lo = q11EdgeS004G034082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P08.a.hi = N3.frac (533659806847) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (533659806847 : Int) * 1099511627776 = (533659806847 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082P08AtanValue.hi = q11EdgeS004G034082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P08_exact : edge (q11EdgeS004G034082X - pinnedEdge 8) q11EdgeS004G034082Y = q11EdgeS004G034082P08 := by
  rw [q11EdgeS004G034082P08U_exact]
  exact q11EdgeS004G034082P08AtU_exact

end Li2Lean.P0.Q11Data
end
