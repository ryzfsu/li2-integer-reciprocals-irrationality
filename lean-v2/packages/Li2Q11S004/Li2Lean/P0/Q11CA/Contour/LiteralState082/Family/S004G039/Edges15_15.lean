/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082E2U : Rat := ((-2641765264651297227439 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082E2LogArgument : Rat := ((63972906655472067860022403836261728494498721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082E2AtanArgument : Rat := ((-2641765264651297227439 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082E2U_exact : q11EdgeS004G039082X - 2 = q11EdgeS004G039082E2U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 1 - (2 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (-2641765264651297227439 : Int) * 7173642109874103445000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082X - (2 : Rat)) = N3.frac (-2641765264651297227439) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082E2U = N3.frac (-2641765264651297227439) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-2641765264651297227439 : Int) * 7173642109874103445000 = (-2641765264651297227439 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X - (2 : Rat)) = q11EdgeS004G039082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082E2LogArgument_exact : q11EdgeS004G039082E2U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082E2LogArgument := by
  have hBridge1 : q11EdgeS004G039082E2U = N3.frac (-2641765264651297227439) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2641765264651297227439 : Int) * (-2641765264651297227439 : Int) * (51461141120558978443111987842560868025000000 : Int) = (6978923713518138480399903836261728494498721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082E2U * q11EdgeS004G039082E2U) = N3.frac (6978923713518138480399903836261728494498721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2U ^ 2) = (q11EdgeS004G039082E2U * q11EdgeS004G039082E2U) := pow_two q11EdgeS004G039082E2U
  have hBridge8 : (q11EdgeS004G039082E2U ^ 2) = N3.frac (6978923713518138480399903836261728494498721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6978923713518138480399903836261728494498721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (63972906655472067860022403836261728494498721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082E2U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082E2LogArgument = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63972906655472067860022403836261728494498721 : Int) * 51461141120558978443111987842560868025000000 = (63972906655472067860022403836261728494498721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082E2U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082E2AtanArgument_exact : q11EdgeS004G039082E2U / q11EdgeS004G039082Y = q11EdgeS004G039082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G039082E2U = N3.frac (-2641765264651297227439) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2641765264651297227439 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (-2641765264651297227439 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082E2U / q11EdgeS004G039082Y) = N3.frac (-2641765264651297227439) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082E2AtanArgument = N3.frac (-2641765264651297227439) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-2641765264651297227439 : Int) * 7549435935350000000000 = (-2641765264651297227439 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082E2U / q11EdgeS004G039082Y) = q11EdgeS004G039082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082E2LogK : Int := 0
def q11EdgeS004G039082E2LogDown : Rat := ((683418140355 : Rat) / 549755813888)
def q11EdgeS004G039082E2LogUp : Rat := ((1366836280711 : Rat) / 1099511627776)
def q11EdgeS004G039082E2LogY : Rat := ((133662326467 : Rat) / 1233173954243)
theorem q11EdgeS004G039082E2LogK_exact : logRed q11EdgeS004G039082E2LogArgument = q11EdgeS004G039082E2LogK := by
  have hBridge1 : q11EdgeS004G039082E2LogArgument = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (114221398511357959020135383585963324651681 : Int) * 63972906655472067860022403836261728494498721 + (-141992087736767396515772017023667276823361 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082E2LogArgument.num = (63972906655472067860022403836261728494498721 : Int) ∧ q11EdgeS004G039082E2LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (114221398511357959020135383585963324651681) (-141992087736767396515772017023667276823361) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 63972906655472067860022403836261728494498721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (63972906655472067860022403836261728494498721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 63972906655472067860022403836261728494498721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63972906655472067860022403836261728494498721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (63972906655472067860022403836261728494498721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082E2LogArgument / pow2z (0 : Int)) = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (63972906655472067860022403836261728494498721 : Int) * 3 ≤ (4 : Int) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13925844515819710192380739861458286616503837 rfl
  have hBridge42 : (q11EdgeS004G039082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt45 : (2 : Int) * 51461141120558978443111987842560868025000000 ≤ (63972906655472067860022403836261728494498721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88996437725298246693843235823663449433496163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G039082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 63972906655472067860022403836261728494498721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G039082E2LogDown_exact : rdn (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK) = q11EdgeS004G039082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G039082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G039082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogArgument = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63972906655472067860022403836261728494498721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (63972906655472067860022403836261728494498721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK) = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51461141120558978443111987842560868025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1366836280710 : Int) * 51461141120558978443111987842560868025000000 ≤ (63972906655472067860022403836261728494498721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2921539093710377095926178677487290110074496 rfl
  have hInt18 : (63972906655472067860022403836261728494498721 : Int) * 1099511627776 < ((1366836280710 : Int)+1) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48539602026848601347185809165073577914925503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK)) = N3.frac (1366836280710) 1099511627776 := root129_rdn_cert (1366836280710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082E2LogDown = N3.frac (683418140355) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1366836280710 : Int) * 549755813888 = (683418140355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK)) = q11EdgeS004G039082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082E2LogUp_exact : rup (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK) = q11EdgeS004G039082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G039082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G039082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogArgument = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63972906655472067860022403836261728494498721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (63972906655472067860022403836261728494498721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK) = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51461141120558978443111987842560868025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1366836280711 : Int)-1) * 51461141120558978443111987842560868025000000 < (63972906655472067860022403836261728494498721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2921539093710377095926178677487290110074495 rfl
  have hInt18 : (63972906655472067860022403836261728494498721 : Int) * 1099511627776 ≤ (1366836280711 : Int) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48539602026848601347185809165073577914925504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK)) = N3.frac (1366836280711) 1099511627776 := root129_rup_cert (1366836280711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082E2LogUp = N3.frac (1366836280711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1366836280711 : Int) * 1099511627776 = (1366836280711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082E2LogArgument / pow2z q11EdgeS004G039082E2LogK)) = q11EdgeS004G039082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082E2LogY_exact : logCoordinate q11EdgeS004G039082E2LogDown = q11EdgeS004G039082E2LogY := by
  have hBridge1 : q11EdgeS004G039082E2LogDown = N3.frac (683418140355) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((683418140355 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (133662326467 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082E2LogDown - (1 : Rat)) = N3.frac (133662326467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((683418140355 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1233173954243 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082E2LogDown + (1 : Rat)) = N3.frac (1233173954243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133662326467 : Int) * 549755813888 * (1233173954243 : Int) = (133662326467 : Int) * 549755813888 * (1233173954243 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082E2LogDown - (1 : Rat)) / (q11EdgeS004G039082E2LogDown + (1 : Rat))) = N3.frac (133662326467) (1233173954243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082E2LogDown = ((q11EdgeS004G039082E2LogDown - (1 : Rat)) / (q11EdgeS004G039082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082E2LogDown = N3.frac (133662326467) (1233173954243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt23 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133662326467 : Int) * 1233173954243 = (133662326467 : Int) * 1233173954243 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082E2LogDown = q11EdgeS004G039082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082E2LogH0 : Rat := ((4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476 : Rat) / 4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255)
def q11EdgeS004G039082E2LogH1 : Rat := ((888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789 : Rat) / 2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495)
def q11EdgeS004G039082E2LogH2 : Rat := ((351110474152023754730827509149960204231526256238390659708207918415376454816 : Rat) / 1740809546503929477962356315722237595365584912433243731096786289903124191255)
def q11EdgeS004G039082E2LogH3 : Rat := ((33008261242612834645678156003378117826255793730217 : Rat) / 228945740745439725892192523799438857072597725743699)
def q11EdgeS004G039082E2LogH4 : Rat := ((16888688573305621233052340 : Rat) / 150551082140908349112601851)
def q11EdgeS004G039082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082E2LogP1 : Rat := ((17865617516570888702089 : Rat) / 1520718001423316657703049)
def q11EdgeS004G039082E2LogP2 : Rat := ((319180289248404568647781402292020862992963921 : Rat) / 2312583239852926524163560846458978354268663896401)
def q11EdgeS004G039082E2LogP3 : Rat := ((5702352966540459557749641140836680303468416572008603100798894330969 : Rat) / 3516786962634200965580517809539873930031484671582310567872295535157826649)
def q11EdgeS004G039082E2LogP4 : Rat := ((101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241 : Rat) / 5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801)
def q11EdgeS004G039082E2LogP5 : Rat := ((1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449 : Rat) / 8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249)
def q11EdgeS004G039082E2LogP6 : Rat := ((32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961 : Rat) / 12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201)
theorem q11EdgeS004G039082E2LogH6_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 6 0 = q11EdgeS004G039082E2LogH6 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082E2LogH5_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 5 1 = q11EdgeS004G039082E2LogH5 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17865617516570888702089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1520718001423316657703049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH6)) = q11EdgeS004G039082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 5 0 q11EdgeS004G039082E2LogH6 q11EdgeS004G039082E2LogH5 q11EdgeS004G039082E2LogH6_exact hBridge32
theorem q11EdgeS004G039082E2LogH4_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 4 2 = q11EdgeS004G039082E2LogH4 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH4 = N3.frac (16888688573305621233052340) (150551082140908349112601851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16727898015656483234733539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17865617516570888702089 : Int) * (1 : Int) * (16727898015656483234733539 : Int) = (17865617516570888702089 : Int) * 1520718001423316657703049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH5) = N3.frac (17865617516570888702089) (16727898015656483234733539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16727898015656483234733539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150551082140908349112601851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16727898015656483234733539 + (17865617516570888702089 : Int) * 9) * (150551082140908349112601851 : Int) = (16888688573305621233052340 : Int) * 9 * 16727898015656483234733539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH5)) = N3.frac (16888688573305621233052340) (150551082140908349112601851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150551082140908349112601851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150551082140908349112601851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16888688573305621233052340 : Int) * 150551082140908349112601851 = (16888688573305621233052340 : Int) * 150551082140908349112601851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH5)) = q11EdgeS004G039082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 4 1 q11EdgeS004G039082E2LogH5 q11EdgeS004G039082E2LogH4 q11EdgeS004G039082E2LogH5_exact hBridge32
theorem q11EdgeS004G039082E2LogH3_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 3 3 = q11EdgeS004G039082E2LogH3 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH3 = N3.frac (33008261242612834645678156003378117826255793730217) (228945740745439725892192523799438857072597725743699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E2LogH4 = N3.frac (16888688573305621233052340) (150551082140908349112601851) := rfl
  have hInt19 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150551082140908349112601851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228945740745439725892192523799438857072597725743699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17865617516570888702089 : Int) * (16888688573305621233052340 : Int) * (228945740745439725892192523799438857072597725743699 : Int) = (301726850407159518222081174886852530170404338260 : Int) * 1520718001423316657703049 * 150551082140908349112601851 := rfl
  have hBridge23 : ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH4) = N3.frac (301726850407159518222081174886852530170404338260) (228945740745439725892192523799438857072597725743699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228945740745439725892192523799438857072597725743699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228945740745439725892192523799438857072597725743699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228945740745439725892192523799438857072597725743699 + (301726850407159518222081174886852530170404338260 : Int) * 7) * (228945740745439725892192523799438857072597725743699 : Int) = (33008261242612834645678156003378117826255793730217 : Int) * 7 * 228945740745439725892192523799438857072597725743699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH4)) = N3.frac (33008261242612834645678156003378117826255793730217) (228945740745439725892192523799438857072597725743699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228945740745439725892192523799438857072597725743699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228945740745439725892192523799438857072597725743699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33008261242612834645678156003378117826255793730217 : Int) * 228945740745439725892192523799438857072597725743699 = (33008261242612834645678156003378117826255793730217 : Int) * 228945740745439725892192523799438857072597725743699 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH4)) = q11EdgeS004G039082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 3 2 q11EdgeS004G039082E2LogH4 q11EdgeS004G039082E2LogH3 q11EdgeS004G039082E2LogH4_exact hBridge32
theorem q11EdgeS004G039082E2LogH2_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 2 4 = q11EdgeS004G039082E2LogH2 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH2 = N3.frac (351110474152023754730827509149960204231526256238390659708207918415376454816) (1740809546503929477962356315722237595365584912433243731096786289903124191255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E2LogH3 = N3.frac (33008261242612834645678156003378117826255793730217) (228945740745439725892192523799438857072597725743699) := rfl
  have hInt19 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228945740745439725892192523799438857072597725743699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348161909300785895592471263144447519073116982486648746219357257980624838251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17865617516570888702089 : Int) * (33008261242612834645678156003378117826255793730217 : Int) * (348161909300785895592471263144447519073116982486648746219357257980624838251 : Int) = (589712970247571827671249201102537031681854750348382697770132086950323313 : Int) * 1520718001423316657703049 * 228945740745439725892192523799438857072597725743699 := rfl
  have hBridge23 : ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH3) = N3.frac (589712970247571827671249201102537031681854750348382697770132086950323313) (348161909300785895592471263144447519073116982486648746219357257980624838251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348161909300785895592471263144447519073116982486648746219357257980624838251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1740809546503929477962356315722237595365584912433243731096786289903124191255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 348161909300785895592471263144447519073116982486648746219357257980624838251 + (589712970247571827671249201102537031681854750348382697770132086950323313 : Int) * 5) * (1740809546503929477962356315722237595365584912433243731096786289903124191255 : Int) = (351110474152023754730827509149960204231526256238390659708207918415376454816 : Int) * 5 * 348161909300785895592471263144447519073116982486648746219357257980624838251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH3)) = N3.frac (351110474152023754730827509149960204231526256238390659708207918415376454816) (1740809546503929477962356315722237595365584912433243731096786289903124191255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1740809546503929477962356315722237595365584912433243731096786289903124191255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1740809546503929477962356315722237595365584912433243731096786289903124191255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351110474152023754730827509149960204231526256238390659708207918415376454816 : Int) * 1740809546503929477962356315722237595365584912433243731096786289903124191255 = (351110474152023754730827509149960204231526256238390659708207918415376454816 : Int) * 1740809546503929477962356315722237595365584912433243731096786289903124191255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH3)) = q11EdgeS004G039082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 2 3 q11EdgeS004G039082E2LogH3 q11EdgeS004G039082E2LogH2 q11EdgeS004G039082E2LogH3_exact hBridge32
theorem q11EdgeS004G039082E2LogH1_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 1 5 = q11EdgeS004G039082E2LogH1 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH1 = N3.frac (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789) (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E2LogH2 = N3.frac (351110474152023754730827509149960204231526256238390659708207918415376454816) (1740809546503929477962356315722237595365584912433243731096786289903124191255) := rfl
  have hInt19 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1740809546503929477962356315722237595365584912433243731096786289903124191255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17865617516570888702089 : Int) * (351110474152023754730827509149960204231526256238390659708207918415376454816 : Int) * (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) = (6272805437261905842245662036855157885677250355526233831813214919306607840899018822926236393310624 : Int) * 1520718001423316657703049 * 1740809546503929477962356315722237595365584912433243731096786289903124191255 := rfl
  have hBridge23 : ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH2) = N3.frac (6272805437261905842245662036855157885677250355526233831813214919306607840899018822926236393310624) (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 + (6272805437261905842245662036855157885677250355526233831813214919306607840899018822926236393310624 : Int) * 3) * (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) = (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789 : Int) * 3 * 2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH2)) = N3.frac (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789) (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789 : Int) * 2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 = (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789 : Int) * 2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH2)) = q11EdgeS004G039082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 1 4 q11EdgeS004G039082E2LogH2 q11EdgeS004G039082E2LogH1 q11EdgeS004G039082E2LogH2_exact hBridge32
theorem q11EdgeS004G039082E2LogH0_exact : hsum (q11EdgeS004G039082E2LogY ^ 2) 0 6 = q11EdgeS004G039082E2LogH0 := by
  have hBridge1 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt2 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge6 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge8 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E2LogH0 = N3.frac (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476) (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E2LogH1 = N3.frac (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789) (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495) := rfl
  have hInt19 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17865617516570888702089 : Int) * (888699610243290523607409636880077487964920569379967557119927869359661138297276742850591834417522789 : Int) * (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) = (15877167323732252767076141412574699262205182342309482669808822409649645328444361890946345899105486578883693308330789406221 : Int) * 1520718001423316657703049 * 2647280414418085853295491924529666990237729957073323969864343963321063591369133172082996794072636495 := rfl
  have hBridge23 : ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH1) = N3.frac (15877167323732252767076141412574699262205182342309482669808822409649645328444361890946345899105486578883693308330789406221) (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 + (15877167323732252767076141412574699262205182342309482669808822409649645328444361890946345899105486578883693308330789406221 : Int) * 1) * (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) = (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476 : Int) * 1 * 4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH1)) = N3.frac (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476) (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476 : Int) * 4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 = (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476 : Int) * 4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082E2LogY ^ 2) * q11EdgeS004G039082E2LogH1)) = q11EdgeS004G039082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 0 5 q11EdgeS004G039082E2LogH1 q11EdgeS004G039082E2LogH0 q11EdgeS004G039082E2LogH1_exact hBridge32
theorem q11EdgeS004G039082E2LogP0_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082E2LogP0 := by
  have hBridge1 : q11EdgeS004G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082E2LogP1_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082E2LogP1 := by
  have hBridge1 : q11EdgeS004G039082E2LogP1 = N3.frac (17865617516570888702089) (1520718001423316657703049) := rfl
  have hBridge2 : q11EdgeS004G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt4 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge8 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge10 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17865617516570888702089 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1 * 1520718001423316657703049 := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogP0 * (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17865617516570888702089 : Int) * 1520718001423316657703049 = (17865617516570888702089 : Int) * 1520718001423316657703049 := rfl
  have hBridge19 : (q11EdgeS004G039082E2LogP0 * (q11EdgeS004G039082E2LogY ^ 2)) = q11EdgeS004G039082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 0 q11EdgeS004G039082E2LogP0 q11EdgeS004G039082E2LogP1 q11EdgeS004G039082E2LogP0_exact hBridge19
theorem q11EdgeS004G039082E2LogP2_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082E2LogP2 := by
  have hBridge1 : q11EdgeS004G039082E2LogP2 = N3.frac (319180289248404568647781402292020862992963921) (2312583239852926524163560846458978354268663896401) := rfl
  have hBridge2 : q11EdgeS004G039082E2LogP1 = N3.frac (17865617516570888702089) (1520718001423316657703049) := rfl
  have hBridge3 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt4 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge8 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge10 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge9.trans hBridge8
  have hInt11 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2312583239852926524163560846458978354268663896401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17865617516570888702089 : Int) * (17865617516570888702089 : Int) * (2312583239852926524163560846458978354268663896401 : Int) = (319180289248404568647781402292020862992963921 : Int) * 1520718001423316657703049 * 1520718001423316657703049 := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogP1 * (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (319180289248404568647781402292020862992963921) (2312583239852926524163560846458978354268663896401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2312583239852926524163560846458978354268663896401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2312583239852926524163560846458978354268663896401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319180289248404568647781402292020862992963921 : Int) * 2312583239852926524163560846458978354268663896401 = (319180289248404568647781402292020862992963921 : Int) * 2312583239852926524163560846458978354268663896401 := rfl
  have hBridge19 : (q11EdgeS004G039082E2LogP1 * (q11EdgeS004G039082E2LogY ^ 2)) = q11EdgeS004G039082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 1 q11EdgeS004G039082E2LogP1 q11EdgeS004G039082E2LogP2 q11EdgeS004G039082E2LogP1_exact hBridge19
theorem q11EdgeS004G039082E2LogP3_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082E2LogP3 := by
  have hBridge1 : q11EdgeS004G039082E2LogP3 = N3.frac (5702352966540459557749641140836680303468416572008603100798894330969) (3516786962634200965580517809539873930031484671582310567872295535157826649) := rfl
  have hBridge2 : q11EdgeS004G039082E2LogP2 = N3.frac (319180289248404568647781402292020862992963921) (2312583239852926524163560846458978354268663896401) := rfl
  have hBridge3 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt4 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge8 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge10 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge9.trans hBridge8
  have hInt11 : (2312583239852926524163560846458978354268663896401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3516786962634200965580517809539873930031484671582310567872295535157826649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319180289248404568647781402292020862992963921 : Int) * (17865617516570888702089 : Int) * (3516786962634200965580517809539873930031484671582310567872295535157826649 : Int) = (5702352966540459557749641140836680303468416572008603100798894330969 : Int) * 2312583239852926524163560846458978354268663896401 * 1520718001423316657703049 := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogP2 * (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (5702352966540459557749641140836680303468416572008603100798894330969) (3516786962634200965580517809539873930031484671582310567872295535157826649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3516786962634200965580517809539873930031484671582310567872295535157826649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3516786962634200965580517809539873930031484671582310567872295535157826649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5702352966540459557749641140836680303468416572008603100798894330969 : Int) * 3516786962634200965580517809539873930031484671582310567872295535157826649 = (5702352966540459557749641140836680303468416572008603100798894330969 : Int) * 3516786962634200965580517809539873930031484671582310567872295535157826649 := rfl
  have hBridge19 : (q11EdgeS004G039082E2LogP2 * (q11EdgeS004G039082E2LogY ^ 2)) = q11EdgeS004G039082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 2 q11EdgeS004G039082E2LogP2 q11EdgeS004G039082E2LogP3 q11EdgeS004G039082E2LogP2_exact hBridge19
theorem q11EdgeS004G039082E2LogP4_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082E2LogP4 := by
  have hBridge1 : q11EdgeS004G039082E2LogP4 = N3.frac (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241) (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801) := rfl
  have hBridge2 : q11EdgeS004G039082E2LogP3 = N3.frac (5702352966540459557749641140836680303468416572008603100798894330969) (3516786962634200965580517809539873930031484671582310567872295535157826649) := rfl
  have hBridge3 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt4 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge8 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge10 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge9.trans hBridge8
  have hInt11 : (3516786962634200965580517809539873930031484671582310567872295535157826649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5702352966540459557749641140836680303468416572008603100798894330969 : Int) * (17865617516570888702089 : Int) * (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 : Int) = (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241 : Int) * 3516786962634200965580517809539873930031484671582310567872295535157826649 * 1520718001423316657703049 := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogP3 * (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241) (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241 : Int) * 5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 = (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241 : Int) * 5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 := rfl
  have hBridge19 : (q11EdgeS004G039082E2LogP3 * (q11EdgeS004G039082E2LogY ^ 2)) = q11EdgeS004G039082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 3 q11EdgeS004G039082E2LogP3 q11EdgeS004G039082E2LogP4 q11EdgeS004G039082E2LogP3_exact hBridge19
theorem q11EdgeS004G039082E2LogP5_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082E2LogP5 := by
  have hBridge1 : q11EdgeS004G039082E2LogP5 = N3.frac (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449) (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249) := rfl
  have hBridge2 : q11EdgeS004G039082E2LogP4 = N3.frac (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241) (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801) := rfl
  have hBridge3 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt4 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge8 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge10 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge9.trans hBridge8
  have hInt11 : (5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101876057044695205081543244109875306097435308335632089842122610184749889276617152407694241 : Int) * (17865617516570888702089 : Int) * (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 : Int) = (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449 : Int) * 5348041241248658289485842271777105030783292842572371656291603966305178972462895297137367260752801 * 1520718001423316657703049 := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogP4 * (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449) (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449 : Int) * 8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 = (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449 : Int) * 8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 := rfl
  have hBridge19 : (q11EdgeS004G039082E2LogP4 * (q11EdgeS004G039082E2LogY ^ 2)) = q11EdgeS004G039082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 4 q11EdgeS004G039082E2LogP4 q11EdgeS004G039082E2LogP5 q11EdgeS004G039082E2LogP4_exact hBridge19
theorem q11EdgeS004G039082E2LogP6_exact : (q11EdgeS004G039082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082E2LogP6 := by
  have hBridge1 : q11EdgeS004G039082E2LogP6 = N3.frac (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961) (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201) := rfl
  have hBridge2 : q11EdgeS004G039082E2LogP5 = N3.frac (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449) (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249) := rfl
  have hBridge3 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hInt4 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge8 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge10 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge9.trans hBridge8
  have hInt11 : (8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1820078669256881740766222160972455997229215054883525902162481905697695635788564724071158230416509022621649969449 : Int) * (17865617516570888702089 : Int) * (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 : Int) = (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961 : Int) * 8132862587921133321422436956797290841062514029853952255341753956503861251719413064251615828311123346231052938011252990249 * 1520718001423316657703049 := rfl
  have hBridge15 : (q11EdgeS004G039082E2LogP5 * (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961) (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961 : Int) * 12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 = (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961 : Int) * 12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 := rfl
  have hBridge19 : (q11EdgeS004G039082E2LogP5 * (q11EdgeS004G039082E2LogY ^ 2)) = q11EdgeS004G039082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2LogY ^ 2) 5 q11EdgeS004G039082E2LogP5 q11EdgeS004G039082E2LogP6 q11EdgeS004G039082E2LogP5_exact hBridge19
def q11EdgeS004G039082E2LogPositive : QI := ⟨((239289660823 : Rat) / 1099511627776), ((119644830413 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082E2LogPositive_exact : logPos q11EdgeS004G039082E2LogArgument q11EdgeS004G039082E2LogK = q11EdgeS004G039082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082E2LogArgument q11EdgeS004G039082E2LogK q11EdgeS004G039082E2LogDown q11EdgeS004G039082E2LogUp q11EdgeS004G039082E2LogY q11EdgeS004G039082E2LogH0 q11EdgeS004G039082E2LogP6 q11EdgeS004G039082E2LogPositive
    q11EdgeS004G039082E2LogDown_exact q11EdgeS004G039082E2LogUp_exact q11EdgeS004G039082E2LogY_exact q11EdgeS004G039082E2LogH0_exact q11EdgeS004G039082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E2LogDown = N3.frac (683418140355) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082E2LogUp = N3.frac (1366836280711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082E2LogY = N3.frac (133662326467) (1233173954243) := rfl
  have hBridge7 : q11EdgeS004G039082E2LogH0 = N3.frac (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476) (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255) := rfl
  have hBridge8 : q11EdgeS004G039082E2LogP6 = N3.frac (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961) (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (683418140355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683418140354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1233173954243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233173954242 rfl
  have hInt15 : (0 : Int) * 1233173954243 ≤ (133662326467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133662326467 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G039082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133662326467 : Int) * (4041644148344693246871182435027233665588149627120015849063977030879060964929553828695496180913111542963254897623901019579476 : Int) * (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) = (540215559619488566410266212924926122245736359026559875407803494270746386688810061507747203265760009216340672711142520661126080164791292 : Int) * 1233173954243 * 4025766981020960994104106293614658966325944444777706366394168208469411319601109466804549835014006056384371204315570230173255 := rfl
  have hBridge21 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0) = N3.frac (540215559619488566410266212924926122245736359026559875407803494270746386688810061507747203265760009216340672711142520661126080164791292) (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (540215559619488566410266212924926122245736359026559875407803494270746386688810061507747203265760009216340672711142520661126080164791292 : Int) * (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) = (1080431119238977132820532425849852244491472718053119750815606988541492773377620123015494406531520018432681345422285041322252160329582584 : Int) * 1 * 4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) = N3.frac (1080431119238977132820532425849852244491472718053119750815606988541492773377620123015494406531520018432681345422285041322252160329582584) (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15251637166144009525722084419786137591614650035858596891252120727913924878388358335978226241960936820090018041389024741688608762968238833191326992199491069843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133662326467 : Int) * (32516829355012779480565525423334272987486906185794872460428454015819363445115643162378884685089901508362820772811750959854406112478961 : Int) * (15251637166144009525722084419786137591614650035858596891252120727913924878388358335978226241960936820090018041389024741688608762968238833191326992199491069843 : Int) = (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * 1233173954243 * 12367790540553888818484962452340516847873600517048636891344286341712065788045606377997782372970452555842902655337139399590079153478333681134569201 := rfl
  have hBridge31 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) = N3.frac (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787) (15251637166144009525722084419786137591614650035858596891252120727913924878388358335978226241960936820090018041389024741688608762968238833191326992199491069843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1233173954243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (133662326467 : Int) * (133662326467 : Int) * (1520718001423316657703049 : Int) = (17865617516570888702089 : Int) * 1233173954243 * 1233173954243 := rfl
  have hBridge36 : (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) = N3.frac (17865617516570888702089) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G039082E2LogY ^ 2) = (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogY) := pow_two q11EdgeS004G039082E2LogY
  have hBridge38 : (q11EdgeS004G039082E2LogY ^ 2) = N3.frac (17865617516570888702089) (1520718001423316657703049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1520718001423316657703049 - (17865617516570888702089 : Int) * 1) * (1520718001423316657703049 : Int) = (1502852383906745769000960 : Int) * 1 * 1520718001423316657703049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2)) = N3.frac (1502852383906745769000960) (1520718001423316657703049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15251637166144009525722084419786137591614650035858596891252120727913924878388358335978226241960936820090018041389024741688608762968238833191326992199491069843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1520718001423316657703049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15072458701854891942328337734869369475634096631507627032971004476797834910842459261807678718423695416256419352791469643874945287072251176835088755010012446720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1502852383906745769000960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * 1520718001423316657703049 * (15072458701854891942328337734869369475634096631507627032971004476797834910842459261807678718423695416256419352791469643874945287072251176835088755010012446720 : Int) = (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * 15251637166144009525722084419786137591614650035858596891252120727913924878388358335978226241960936820090018041389024741688608762968238833191326992199491069843 * (1502852383906745769000960 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))) = N3.frac (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787) (15072458701854891942328337734869369475634096631507627032971004476797834910842459261807678718423695416256419352791469643874945287072251176835088755010012446720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15072458701854891942328337734869369475634096631507627032971004476797834910842459261807678718423695416256419352791469643874945287072251176835088755010012446720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * (7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 : Int) = (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * 1 * 15072458701854891942328337734869369475634096631507627032971004476797834910842459261807678718423695416256419352791469643874945287072251176835088755010012446720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2)))) = N3.frac (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787) (7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G039082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G039082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G039082E2LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G039082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1366836280711 : Int) * 549755813888 - (683418140355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G039082E2LogUp - q11EdgeS004G039082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1366836280710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (683418140355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1366836280710 : Int) = (1 : Int) * 1099511627776 * (683418140355 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G039082E2LogUp - q11EdgeS004G039082E2LogDown) / q11EdgeS004G039082E2LogDown) = N3.frac (1) (1366836280710) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1080431119238977132820532425849852244491472718053119750815606988541492773377620123015494406531520018432681345422285041322252160329582584 : Int) * 7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 - (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * 4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965) * (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) = (54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717 : Int) * 4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 * 7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) = N3.frac (54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717) (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G039082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717 : Int) * 1 + (0 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) * (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) = (54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogK : Rat) * L2.lo)) = N3.frac (54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717) (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1080431119238977132820532425849852244491472718053119750815606988541492773377620123015494406531520018432681345422285041322252160329582584 : Int) * 7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 + (4346275060921447173888427940919093975723574260493516000700415559358544939301172932938562777125832902655667080820573494329960240594563207850960787 : Int) * 4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965) * (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) = (54124282773321102963969037638886967366919525454606559281459926742448215041307111871524326495955879711561009203468746885699745048671520598917143507592531548659 : Int) * 4964470986846522802367224967300371779214079892568063310978251779213103119702924814629268065667775103839865453530975807156126539332370965 * 7536229350927445971164168867434684737817048315753813516485502238398917455421229630903839359211847708128209676395734821937472643536125588417544377505006223360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) = N3.frac (54124282773321102963969037638886967366919525454606559281459926742448215041307111871524326495955879711561009203468746885699745048671520598917143507592531548659) (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1366836280710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54124282773321102963969037638886967366919525454606559281459926742448215041307111871524326495955879711561009203468746885699745048671520598917143507592531548659 : Int) * 1366836280710 + (1 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) * (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) = (54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 * 1366836280710 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogUp - q11EdgeS004G039082E2LogDown) / q11EdgeS004G039082E2LogDown)) = N3.frac (54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787) (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G039082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787 : Int) * 1 + (0 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) * (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Int) = (54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogUp - q11EdgeS004G039082E2LogDown) / q11EdgeS004G039082E2LogDown)) + ((q11EdgeS004G039082E2LogK : Rat) * L2.hi)) = N3.frac (54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787) (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (239289660823 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 ≤ (54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151124499213010948995453471177910605234102534430801531751011346801164254912690369890783344017982420545298953177374035700519729071263405002860054550663661617152 rfl
  have hInt114 : (54124282773034248809948222125410331122818865252208803380267354686401987614389447905530449082381934568270704231893472858365587198045743223037902335874368136717 : Int) * 1099511627776 < ((239289660823 : Int)+1) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97571069367594768052964101447433991113860059989074314293010227066000021116210207929043354836008553822931966143685213423416868165428739414918909907001543753727 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogK : Rat) * L2.lo))) = N3.frac (239289660823) 1099511627776 := root129_rdn_cert (239289660823 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((239289660826 : Int)-1) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 < (54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169188745097749779230048108315020955039440577571266080198714629847433173906646321802903634901819374979666063385744182121641350966559576010086307662151351795711 rfl
  have hInt118 : (54124282773503052749828849151270843655916472792849680823615114158979065764797024110575416717305252031189470212297122148794834105223650870938222470526419212787 : Int) * 1099511627776 ≤ (239289660826 : Int) * 248695568580605717048417572625344596347962594419875846044021573867164276028900577819826698853990974368230919321059249123936597236692144417778964457665205370880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79506823482855937818369464310323641308522016848609765845306944019731102122254256016923063952171599388564855935315067002295246270132568407692656795513853575168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogUp - q11EdgeS004G039082E2LogDown) / q11EdgeS004G039082E2LogDown)) + ((q11EdgeS004G039082E2LogK : Rat) * L2.hi))) = N3.frac (239289660826) 1099511627776 := root129_rup_cert (239289660826 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G039082E2LogPositive.lo = N3.frac (239289660823) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G039082E2LogPositive.hi = N3.frac (119644830413) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (239289660823 : Int) * 1099511627776 = (239289660823 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogK : Rat) * L2.lo))) = q11EdgeS004G039082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (239289660826 : Int) * 549755813888 = (119644830413 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082E2LogY * q11EdgeS004G039082E2LogP6) / ((1 : Rat) - (q11EdgeS004G039082E2LogY ^ 2))))) + ((q11EdgeS004G039082E2LogUp - q11EdgeS004G039082E2LogDown) / q11EdgeS004G039082E2LogDown)) + ((q11EdgeS004G039082E2LogK : Rat) * L2.hi))) = q11EdgeS004G039082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G039082E2LogValue : QI := ⟨((239289660823 : Rat) / 1099511627776), ((119644830413 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082E2LogValue_exact : logI q11EdgeS004G039082E2LogArgument = q11EdgeS004G039082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082E2LogArgument q11EdgeS004G039082E2LogK q11EdgeS004G039082E2LogPositive q11EdgeS004G039082E2LogValue q11EdgeS004G039082E2LogK_exact q11EdgeS004G039082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E2LogArgument = N3.frac (63972906655472067860022403836261728494498721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (63972906655472067860022403836261728494498721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63972906655472067860022403836261728494498720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082E2LogPositive.lo = N3.frac (239289660823) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082E2LogPositive.hi = N3.frac (119644830413) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G039082E2LogValue.lo = N3.frac (239289660823) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082E2LogValue.hi = N3.frac (119644830413) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239289660823 : Int) * 1099511627776 = (239289660823 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082E2LogPositive.lo = q11EdgeS004G039082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119644830413 : Int) * 549755813888 = (119644830413 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G039082E2LogPositive.hi = q11EdgeS004G039082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082E2AtanMagnitude : Rat := ((2641765264651297227439 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082E2AtanReduced : Rat := ((2641765264651297227439 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082E2AtanRatio : Rat := ((3017625123255188909756 : Rat) / 32839509006051297227439)
def q11EdgeS004G039082E2AtanDown : Rat := ((50517105945 : Rat) / 549755813888)
def q11EdgeS004G039082E2AtanUp : Rat := ((101034211891 : Rat) / 1099511627776)
def q11EdgeS004G039082E2AtanIndex : Nat := 1
theorem q11EdgeS004G039082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082E2AtanArgument = q11EdgeS004G039082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082E2AtanArgument = N3.frac (-2641765264651297227439) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-2641765264651297227439 : Int) * 1 < (0 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641765264651297227438 rfl
  have hBridge6 : q11EdgeS004G039082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G039082E2AtanArgument) = N3.frac (2641765264651297227439) (7549435935350000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2641765264651297227439) (7549435935350000000000))
  have hBridge8 : q11EdgeS004G039082E2AtanMagnitude = N3.frac (2641765264651297227439) (7549435935350000000000) := rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2641765264651297227439 : Int) * 7549435935350000000000 = (2641765264651297227439 : Int) * 7549435935350000000000 := rfl
  have hBridge12 : (-q11EdgeS004G039082E2AtanArgument) = q11EdgeS004G039082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G039082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082E2AtanMagnitude = q11EdgeS004G039082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G039082E2AtanMagnitude = N3.frac (2641765264651297227439) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (2641765264651297227439 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4907670670698702772561 rfl
  have hBridge6 : q11EdgeS004G039082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082E2AtanReduced = N3.frac (2641765264651297227439) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2641765264651297227439 : Int) * 7549435935350000000000 = (2641765264651297227439 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082E2AtanMagnitude = q11EdgeS004G039082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082E2AtanIndex_exact : atIdx q11EdgeS004G039082E2AtanReduced = q11EdgeS004G039082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G039082E2AtanReduced = N3.frac (2641765264651297227439) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt12 : (1 : Int) * 7549435935350000000000 ≤ (2641765264651297227439 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13584686181860377819512 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2641765264651297227439 : Int) * 8 < (3 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1514185688839622180487 rfl
  have hBridge25 : q11EdgeS004G039082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G039082E2AtanIndex]
theorem q11EdgeS004G039082E2AtanRatio_exact : (q11EdgeS004G039082E2AtanReduced - (q11EdgeS004G039082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082E2AtanReduced * ((q11EdgeS004G039082E2AtanIndex : Rat) / 4)) = q11EdgeS004G039082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G039082E2AtanReduced = N3.frac (2641765264651297227439) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G039082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G039082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2641765264651297227439 : Int) * 4 - (1 : Int) * 7549435935350000000000) * (7549435935350000000000 : Int) = (754406280813797227439 : Int) * 7549435935350000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082E2AtanReduced - ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (754406280813797227439) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2641765264651297227439 : Int) * (1 : Int) * (30197743741400000000000 : Int) = (2641765264651297227439 : Int) * 7549435935350000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082E2AtanReduced * ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2641765264651297227439) (30197743741400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30197743741400000000000 + (2641765264651297227439 : Int) * 1) * (30197743741400000000000 : Int) = (32839509006051297227439 : Int) * 1 * 30197743741400000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082E2AtanReduced * ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (32839509006051297227439) (30197743741400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32839509006051297227439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32839509006051297227439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754406280813797227439 : Int) * 30197743741400000000000 * (32839509006051297227439 : Int) = (3017625123255188909756 : Int) * 7549435935350000000000 * (32839509006051297227439 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082E2AtanReduced - ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082E2AtanReduced * ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3017625123255188909756) (32839509006051297227439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082E2AtanRatio = N3.frac (3017625123255188909756) (32839509006051297227439) := rfl
  have hInt35 : (32839509006051297227439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32839509006051297227439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3017625123255188909756 : Int) * 32839509006051297227439 = (3017625123255188909756 : Int) * 32839509006051297227439 := rfl
  have hBridge38 : ((q11EdgeS004G039082E2AtanReduced - ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082E2AtanReduced * ((q11EdgeS004G039082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082E2AtanDown_exact : rdn q11EdgeS004G039082E2AtanRatio = q11EdgeS004G039082E2AtanDown := by
  have hBridge1 : q11EdgeS004G039082E2AtanRatio = N3.frac (3017625123255188909756) (32839509006051297227439) := rfl
  have hInt2 : 0 < (32839509006051297227439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101034211890 : Int) * 32839509006051297227439 ≤ (3017625123255188909756 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7115333717760878932946 rfl
  have hInt4 : (3017625123255188909756 : Int) * 1099511627776 < ((101034211890 : Int)+1) * 32839509006051297227439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25724175288290418294492 rfl
  have hBridge5 : (rdn q11EdgeS004G039082E2AtanRatio) = N3.frac (101034211890) 1099511627776 := root129_rdn_cert (101034211890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101034211890 : Int) * 549755813888 = (50517105945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082E2AtanRatio) = q11EdgeS004G039082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082E2AtanUp_exact : rup q11EdgeS004G039082E2AtanRatio = q11EdgeS004G039082E2AtanUp := by
  have hBridge1 : q11EdgeS004G039082E2AtanRatio = N3.frac (3017625123255188909756) (32839509006051297227439) := rfl
  have hInt2 : 0 < (32839509006051297227439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101034211891 : Int)-1) * 32839509006051297227439 < (3017625123255188909756 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7115333717760878932945 rfl
  have hInt4 : (3017625123255188909756 : Int) * 1099511627776 ≤ (101034211891 : Int) * 32839509006051297227439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25724175288290418294493 rfl
  have hBridge5 : (rup q11EdgeS004G039082E2AtanRatio) = N3.frac (101034211891) 1099511627776 := root129_rup_cert (101034211891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082E2AtanUp = N3.frac (101034211891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101034211891 : Int) * 1099511627776 = (101034211891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082E2AtanRatio) = q11EdgeS004G039082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082E2AtanH0 : Rat := ((193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G039082E2AtanH1 : Rat := ((639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G039082E2AtanH2 : Rat := ((2113000580489519697380115493716390471857909091060333091367561518011309293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G039082E2AtanH3 : Rat := ((998229166287539699316975855907949176466585240871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G039082E2AtanH4 : Rat := ((3301578202002705041354759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G039082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082E2AtanP1 : Rat := ((2551977993058354343025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G039082E2AtanP2 : Rat := ((6512591677054146047394951326999879366150625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G039082E2AtanP3 : Rat := ((16619990637617181791064428425757971753460114027861598145068140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G039082E2AtanP4 : Rat := ((42413850352034934524216546882527535795378074031703059540660966465811275615030187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G039082E2AtanP5 : Rat := ((108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G039082E2AtanP6 : Rat := ((276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G039082E2AtanH6_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 6 0 = q11EdgeS004G039082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082E2AtanH5_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 5 1 = q11EdgeS004G039082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2551977993058354343025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH6)) = q11EdgeS004G039082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E2AtanDown ^ 2) 5 0 q11EdgeS004G039082E2AtanH6 q11EdgeS004G039082E2AtanH5 q11EdgeS004G039082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36d31cda1c4c72a9 : q11EdgeS004G039082E2AtanH4 = N3.frac (3301578202002705041354759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanH4_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 4 2 = q11EdgeS004G039082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH4 = N3.frac (3301578202002705041354759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36d31cda1c4c72a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2551977993058354343025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2551977993058354343025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH5) = N3.frac (-2551977993058354343025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2551977993058354343025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3301578202002705041354759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH5)) = N3.frac (3301578202002705041354759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3301578202002705041354759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3301578202002705041354759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH5)) = q11EdgeS004G039082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E2AtanDown ^ 2) 4 1 q11EdgeS004G039082E2AtanH5 q11EdgeS004G039082E2AtanH4 q11EdgeS004G039082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4bd7d3c55ee1bb8 : q11EdgeS004G039082E2AtanH3 = N3.frac (998229166287539699316975855907949176466585240871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanH3_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 3 3 = q11EdgeS004G039082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH3 = N3.frac (998229166287539699316975855907949176466585240871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4bd7d3c55ee1bb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E2AtanH4 = N3.frac (3301578202002705041354759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36d31cda1c4c72a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2551977993058354343025 : Int) * (3301578202002705041354759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-936172768208008135436780940642199935266911775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH4) = N3.frac (-936172768208008135436780940642199935266911775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-936172768208008135436780940642199935266911775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998229166287539699316975855907949176466585240871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH4)) = N3.frac (998229166287539699316975855907949176466585240871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998229166287539699316975855907949176466585240871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998229166287539699316975855907949176466585240871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH4)) = q11EdgeS004G039082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E2AtanDown ^ 2) 3 2 q11EdgeS004G039082E2AtanH4 q11EdgeS004G039082E2AtanH3 q11EdgeS004G039082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85f4c40ae34a0b57 : q11EdgeS004G039082E2AtanH2 = N3.frac (2113000580489519697380115493716390471857909091060333091367561518011309293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanH2_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 2 4 = q11EdgeS004G039082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH2 = N3.frac (2113000580489519697380115493716390471857909091060333091367561518011309293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85f4c40ae34a0b57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E2AtanH3 = N3.frac (998229166287539699316975855907949176466585240871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4bd7d3c55ee1bb8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2551977993058354343025 : Int) * (998229166287539699316975855907949176466585240871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2547458864394789829957862372986673499406494473629193524499188583774775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH3) = N3.frac (-2547458864394789829957862372986673499406494473629193524499188583774775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2547458864394789829957862372986673499406494473629193524499188583774775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113000580489519697380115493716390471857909091060333091367561518011309293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH3)) = N3.frac (2113000580489519697380115493716390471857909091060333091367561518011309293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113000580489519697380115493716390471857909091060333091367561518011309293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113000580489519697380115493716390471857909091060333091367561518011309293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH3)) = q11EdgeS004G039082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E2AtanDown ^ 2) 2 3 q11EdgeS004G039082E2AtanH3 q11EdgeS004G039082E2AtanH2 q11EdgeS004G039082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_080b0120b8f86e35 : q11EdgeS004G039082E2AtanH1 = N3.frac (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanH1_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 1 5 = q11EdgeS004G039082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH1 = N3.frac (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_080b0120b8f86e35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E2AtanH2 = N3.frac (2113000580489519697380115493716390471857909091060333091367561518011309293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85f4c40ae34a0b57
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2551977993058354343025 : Int) * (2113000580489519697380115493716390471857909091060333091367561518011309293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1078466196145756439107996810120194344182142661008048224115735181244591158406442121462618446265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH2) = N3.frac (-1078466196145756439107996810120194344182142661008048224115735181244591158406442121462618446265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1078466196145756439107996810120194344182142661008048224115735181244591158406442121462618446265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH2)) = N3.frac (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH2)) = q11EdgeS004G039082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E2AtanDown ^ 2) 1 4 q11EdgeS004G039082E2AtanH2 q11EdgeS004G039082E2AtanH1 q11EdgeS004G039082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46387adbe7e9c5da : q11EdgeS004G039082E2AtanH0 = N3.frac (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanH0_exact : hsum (-q11EdgeS004G039082E2AtanDown ^ 2) 0 6 = q11EdgeS004G039082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge8 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (-2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E2AtanH0 = N3.frac (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46387adbe7e9c5da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E2AtanH1 = N3.frac (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_080b0120b8f86e35
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2551977993058354343025 : Int) * (639229452059648966403053632128450013937798291632062821288286403059043253419738964072206209872597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-543766498056991500094320261912364225608833414697637561881451730083204066513615549151751787456078183265753888961861975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH1) = N3.frac (-543766498056991500094320261912364225608833414697637561881451730083204066513615549151751787456078183265753888961861975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-543766498056991500094320261912364225608833414697637561881451730083204066513615549151751787456078183265753888961861975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH1)) = N3.frac (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082E2AtanDown ^ 2)) * q11EdgeS004G039082E2AtanH1)) = q11EdgeS004G039082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E2AtanDown ^ 2) 0 5 q11EdgeS004G039082E2AtanH1 q11EdgeS004G039082E2AtanH0 q11EdgeS004G039082E2AtanH1_exact hBridge33
theorem q11EdgeS004G039082E2AtanP0_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79c56039be26843b : q11EdgeS004G039082E2AtanP1 = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanP1_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP1 = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79c56039be26843b
  have hBridge2 : q11EdgeS004G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge10 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2551977993058354343025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2AtanP0 * (q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2551977993058354343025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2551977993058354343025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E2AtanP0 * (q11EdgeS004G039082E2AtanDown ^ 2)) = q11EdgeS004G039082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2AtanDown ^ 2) 0 q11EdgeS004G039082E2AtanP0 q11EdgeS004G039082E2AtanP1 q11EdgeS004G039082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3948939fd7b2397e : q11EdgeS004G039082E2AtanP2 = N3.frac (6512591677054146047394951326999879366150625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanP2_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP2 = N3.frac (6512591677054146047394951326999879366150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3948939fd7b2397e
  have hBridge2 : q11EdgeS004G039082E2AtanP1 = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79c56039be26843b
  have hBridge3 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge10 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2551977993058354343025 : Int) * (2551977993058354343025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6512591677054146047394951326999879366150625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2AtanP1 * (q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (6512591677054146047394951326999879366150625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6512591677054146047394951326999879366150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6512591677054146047394951326999879366150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E2AtanP1 * (q11EdgeS004G039082E2AtanDown ^ 2)) = q11EdgeS004G039082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2AtanDown ^ 2) 1 q11EdgeS004G039082E2AtanP1 q11EdgeS004G039082E2AtanP2 q11EdgeS004G039082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22f02be04db56ffa : q11EdgeS004G039082E2AtanP3 = N3.frac (16619990637617181791064428425757971753460114027861598145068140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanP3_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP3 = N3.frac (16619990637617181791064428425757971753460114027861598145068140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22f02be04db56ffa
  have hBridge2 : q11EdgeS004G039082E2AtanP2 = N3.frac (6512591677054146047394951326999879366150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3948939fd7b2397e
  have hBridge3 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge10 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6512591677054146047394951326999879366150625 : Int) * (2551977993058354343025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (16619990637617181791064428425757971753460114027861598145068140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2AtanP2 * (q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (16619990637617181791064428425757971753460114027861598145068140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16619990637617181791064428425757971753460114027861598145068140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (16619990637617181791064428425757971753460114027861598145068140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E2AtanP2 * (q11EdgeS004G039082E2AtanDown ^ 2)) = q11EdgeS004G039082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2AtanDown ^ 2) 2 q11EdgeS004G039082E2AtanP2 q11EdgeS004G039082E2AtanP3 q11EdgeS004G039082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fbd452a5414fae7 : q11EdgeS004G039082E2AtanP4 = N3.frac (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanP4_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP4 = N3.frac (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fbd452a5414fae7
  have hBridge2 : q11EdgeS004G039082E2AtanP3 = N3.frac (16619990637617181791064428425757971753460114027861598145068140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22f02be04db56ffa
  have hBridge3 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge10 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16619990637617181791064428425757971753460114027861598145068140625 : Int) * (2551977993058354343025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2AtanP3 * (q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E2AtanP3 * (q11EdgeS004G039082E2AtanDown ^ 2)) = q11EdgeS004G039082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2AtanDown ^ 2) 3 q11EdgeS004G039082E2AtanP3 q11EdgeS004G039082E2AtanP4 q11EdgeS004G039082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3c6d8f34b7a3ff0 : q11EdgeS004G039082E2AtanP5 = N3.frac (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanP5_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP5 = N3.frac (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3c6d8f34b7a3ff0
  have hBridge2 : q11EdgeS004G039082E2AtanP4 = N3.frac (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fbd452a5414fae7
  have hBridge3 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge10 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42413850352034934524216546882527535795378074031703059540660966465811275615030187890625 : Int) * (2551977993058354343025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2AtanP4 * (q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E2AtanP4 * (q11EdgeS004G039082E2AtanDown ^ 2)) = q11EdgeS004G039082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2AtanDown ^ 2) 4 q11EdgeS004G039082E2AtanP4 q11EdgeS004G039082E2AtanP5 q11EdgeS004G039082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e270ec1ca2765fc : q11EdgeS004G039082E2AtanP6 = N3.frac (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanP6_exact : (q11EdgeS004G039082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G039082E2AtanP6 = N3.frac (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e270ec1ca2765fc
  have hBridge2 : q11EdgeS004G039082E2AtanP5 = N3.frac (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3c6d8f34b7a3ff0
  have hBridge3 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50517105945 : Int) * (50517105945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2551977993058354343025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E2AtanDown ^ 2) = (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanDown) := pow_two q11EdgeS004G039082E2AtanDown
  have hBridge10 : (q11EdgeS004G039082E2AtanDown ^ 2) = N3.frac (2551977993058354343025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108239212699263488045450216786672575112488602246442450600145320156239091233188552639682380445524732431640625 : Int) * (2551977993058354343025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E2AtanP5 * (q11EdgeS004G039082E2AtanDown ^ 2)) = N3.frac (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E2AtanP5 * (q11EdgeS004G039082E2AtanDown ^ 2)) = q11EdgeS004G039082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E2AtanDown ^ 2) 5 q11EdgeS004G039082E2AtanP5 q11EdgeS004G039082E2AtanP6 q11EdgeS004G039082E2AtanP5_exact hBridge19
def q11EdgeS004G039082E2AtanSeries : QI := ⟨((38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795 : Rat) / (1001 * 2 ^ 507)), ((38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G039082E2AtanShifted : QI := ⟨((67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Rat) / (477313995361328125 * 2 ^ 507)), ((67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G039082E2AtanPositive : QI := ⟨((67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Rat) / (477313995361328125 * 2 ^ 507)), ((67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G039082E2AtanValue : QI := ⟨((-370108162171 : Rat) / 1099511627776), ((-370108162169 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a15a5ee4296ab62d : q11EdgeS004G039082E2AtanSeries.lo = N3.frac (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ebd60f0bbf49df1 : q11EdgeS004G039082E2AtanSeries.hi = N3.frac (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanSeries_exact : atser q11EdgeS004G039082E2AtanRatio = q11EdgeS004G039082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082E2AtanRatio q11EdgeS004G039082E2AtanDown q11EdgeS004G039082E2AtanUp q11EdgeS004G039082E2AtanH0 q11EdgeS004G039082E2AtanP6 q11EdgeS004G039082E2AtanSeries
    q11EdgeS004G039082E2AtanDown_exact q11EdgeS004G039082E2AtanUp_exact q11EdgeS004G039082E2AtanH0_exact q11EdgeS004G039082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E2AtanDown = N3.frac (50517105945) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082E2AtanUp = N3.frac (101034211891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082E2AtanH0 = N3.frac (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46387adbe7e9c5da
  have hBridge7 : q11EdgeS004G039082E2AtanP6 = N3.frac (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e270ec1ca2765fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (50517105945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50517105945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (50517105945 : Int) * (193629320037775002058016789351595364605824121710156083617767738166039712823424638343897752316616786094629308847270127273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (9781592874406591181037427184263290888563320320468529458605051713336848173778317532941992098025899367107791590539670843483774937985 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanH0) = N3.frac (9781592874406591181037427184263290888563320320468529458605051713336848173778317532941992098025899367107791590539670843483774937985) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50517105945 : Int) * (276224088794482776947016294762929776124640517092725734329452187988903979600662040079727248472071947358326954447202924394775390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) = N3.frac (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) / (13 : Rat)) = N3.frac (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((9781592874406591181037427184263290888563320320468529458605051713336848173778317532941992098025899367107791590539670843483774937985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanH0) - ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) / (13 : Rat))) = N3.frac (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((9781592874406591181037427184263290888563320320468529458605051713336848173778317532941992098025899367107791590539670843483774937985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13954041558191973774510225814180272159083596527012809309948859714447518821918763070847417657766997938363065635758539040564693412681884765625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (38431965594194039860487078573402235165365383558306535911023737137070840620334761235272596939829071001452692794824724925617176357141082097053291586365563045 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanH0) + ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) / (13 : Rat))) = N3.frac (38431965594194039860487078573402235165365383558306535911023737137070840620334761235272596939829071001452692794824724925617176357141082097053291586365563045) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((101034211891 : Int) * 549755813888 - (50517105945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G039082E2AtanUp - q11EdgeS004G039082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((38431965594194039860487078573402235165365383558306535911023737137070840620334761235272596939829071001452692794824724925617176357141082097053291586365563045 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanH0) + ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G039082E2AtanUp - q11EdgeS004G039082E2AtanDown)) = N3.frac (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082E2AtanSeries.lo = N3.frac (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a15a5ee4296ab62d
  have hBridge52 : q11EdgeS004G039082E2AtanSeries.hi = N3.frac (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ebd60f0bbf49df1
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanH0) - ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) / (13 : Rat))) = q11EdgeS004G039082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanH0) + ((q11EdgeS004G039082E2AtanDown * q11EdgeS004G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G039082E2AtanUp - q11EdgeS004G039082E2AtanDown)) = q11EdgeS004G039082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1661fe39dc4e87ef : q11EdgeS004G039082E2AtanShifted.lo = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c81a2df85cd8bc0e : q11EdgeS004G039082E2AtanShifted.hi = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanShifted_exact : atanS q11EdgeS004G039082E2AtanReduced = q11EdgeS004G039082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082E2AtanReduced q11EdgeS004G039082E2AtanRatio q11EdgeS004G039082E2AtanIndex q11EdgeS004G039082E2AtanSeries q11EdgeS004G039082E2AtanShifted
    q11EdgeS004G039082E2AtanIndex_exact q11EdgeS004G039082E2AtanRatio_exact q11EdgeS004G039082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082E2AtanSeries.lo = N3.frac (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a15a5ee4296ab62d
  have hBridge9 : q11EdgeS004G039082E2AtanSeries.hi = N3.frac (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ebd60f0bbf49df1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (38431965594191890938087117009440960590589999796394037037158577164437108495938736317374021450316160499133396677142217013509269542128835134267738576111656795 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G039082E2AtanSeries.lo) = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (38431965594575493754391657213979991369835959665735045034657481780870891415816328265370080507424337897102907084757706707606010345119395503261173370251255973 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G039082E2AtanSeries.hi) = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082E2AtanShifted.lo = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1661fe39dc4e87ef
  have hBridge21 : q11EdgeS004G039082E2AtanShifted.hi = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c81a2df85cd8bc0e
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G039082E2AtanSeries.lo) = q11EdgeS004G039082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G039082E2AtanSeries.hi) = q11EdgeS004G039082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_74951658b8749ea4 : q11EdgeS004G039082E2AtanPositive.lo = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81bdbc65c8be5f4a : q11EdgeS004G039082E2AtanPositive.hi = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E2AtanPositive_exact : atanP q11EdgeS004G039082E2AtanMagnitude = q11EdgeS004G039082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082E2AtanMagnitude q11EdgeS004G039082E2AtanReduced q11EdgeS004G039082E2AtanShifted q11EdgeS004G039082E2AtanPositive
    q11EdgeS004G039082E2AtanReduced_exact q11EdgeS004G039082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E2AtanMagnitude = N3.frac (2641765264651297227439) (7549435935350000000000) := rfl
  have hInt5 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (2641765264651297227439 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4907670670698702772561 rfl
  have hBridge8 : q11EdgeS004G039082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082E2AtanShifted.lo = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1661fe39dc4e87ef
  have hBridge10 : q11EdgeS004G039082E2AtanShifted.hi = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c81a2df85cd8bc0e
  have hBridge11 : q11EdgeS004G039082E2AtanPositive.lo = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74951658b8749ea4
  have hBridge12 : q11EdgeS004G039082E2AtanPositive.hi = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81bdbc65c8be5f4a
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082E2AtanShifted.lo = q11EdgeS004G039082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082E2AtanShifted.hi = q11EdgeS004G039082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082E2AtanValue_exact : atanI q11EdgeS004G039082E2AtanArgument = q11EdgeS004G039082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082E2AtanArgument q11EdgeS004G039082E2AtanMagnitude q11EdgeS004G039082E2AtanPositive q11EdgeS004G039082E2AtanValue
    q11EdgeS004G039082E2AtanMagnitude_exact q11EdgeS004G039082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E2AtanArgument = N3.frac (-2641765264651297227439) (7549435935350000000000) := rfl
  have hInt5 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-2641765264651297227439 : Int) * 1 < (0 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641765264651297227438 rfl
  have hBridge8 : q11EdgeS004G039082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082E2AtanPositive.lo = N3.frac (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74951658b8749ea4
  have hBridge10 : q11EdgeS004G039082E2AtanPositive.hi = N3.frac (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81bdbc65c8be5f4a
  have hBridge11 : (-q11EdgeS004G039082E2AtanPositive.hi) = N3.frac (-67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-370108162171 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68596776730023508610061686598414120301123964032704386698782929271059866460862472134886579874292757615191105119744189023867970181277693052046740902944513694558287942385664 rfl
  have hInt14 : (-67319488346988860100776462462391391604344272371532443877194867313443407767354686856765611576114263588528465137748351732036222232730719216779252623226452496687852077507561 : Int) * 1099511627776 < ((-370108162171 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131394922397420217701168958331055285910354227378984325109858102190379948614886992552500710312366792025192047395617604865306008932640231657815432932319486305441712057614335 rfl
  have hBridge15 : (rdn (-q11EdgeS004G039082E2AtanPositive.hi)) = N3.frac (-370108162171) 1099511627776 := root129_rdn_cert (-370108162171 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G039082E2AtanPositive.lo) = N3.frac (-67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-370108162169 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69723431397040954354797791638851014859054548684870481499357795053849885665333456881818838637451541382053237953039948145992735495479892731260587972153256243000282963771391 rfl
  have hInt19 : (-67319488346805944023571106728445514285824651567560551879929369895714700200820919985876471485534442154170975709993684168697180322025938446215186322150983677411865522805783 : Int) * 1099511627776 ≤ (-370108162169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130268267730402771956432853290618391352423642726818230309283236407589929410416007805568451549208008258329914562321845743181243618438031978601585863110743756999717036228608 rfl
  have hBridge20 : (rup (-q11EdgeS004G039082E2AtanPositive.lo)) = N3.frac (-370108162169) 1099511627776 := root129_rup_cert (-370108162169 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G039082E2AtanValue.lo = N3.frac (-370108162171) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G039082E2AtanValue.hi = N3.frac (-370108162169) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-370108162171 : Int) * 1099511627776 = (-370108162171 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G039082E2AtanPositive.hi)) = q11EdgeS004G039082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-370108162169 : Int) * 1099511627776 = (-370108162169 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G039082E2AtanPositive.lo)) = q11EdgeS004G039082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G039082E2 : EV := ⟨⟨((-7162672289 : Rat) / 274877906944), ((-223833509 : Rat) / 8589934592)⟩, ⟨((239289660823 : Rat) / 2199023255552), ((119644830413 : Rat) / 1099511627776)⟩, ⟨((-370108162171 : Rat) / 1099511627776), ((-370108162169 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082E2AtU_exact : edge q11EdgeS004G039082E2U q11EdgeS004G039082Y = q11EdgeS004G039082E2 := by
  refine q11Edge082_exact q11EdgeS004G039082E2U q11EdgeS004G039082Y q11EdgeS004G039082E2LogArgument q11EdgeS004G039082E2AtanArgument q11EdgeS004G039082E2LogValue q11EdgeS004G039082E2AtanValue q11EdgeS004G039082E2
    q11EdgeS004G039082E2LogArgument_exact q11EdgeS004G039082E2AtanArgument_exact q11EdgeS004G039082E2LogValue_exact q11EdgeS004G039082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E2U = N3.frac (-2641765264651297227439) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt16 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-2641765264651297227439 : Int) * 1 < (0 : Int) * 7173642109874103445000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641765264651297227438 rfl
  have hBridge19 : q11EdgeS004G039082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082E2LogValue.lo = N3.frac (239289660823) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082E2LogValue.hi = N3.frac (119644830413) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (239289660823 : Int) * (2199023255552 : Int) = (239289660823 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) = N3.frac (239289660823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (119644830413 : Int) * (1099511627776 : Int) = (119644830413 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) = N3.frac (119644830413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082E2AtanValue.lo = N3.frac (-370108162171) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082E2AtanValue.hi = N3.frac (-370108162169) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((119644830413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-979866797363 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) - (1 : Rat)) = N3.frac (-979866797363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-2641765264651297227439 : Int) * (-979866797363 : Int) * (7887502913310134521240559288320000 : Int) = (2588578069258684727214054336443357 : Int) * 7173642109874103445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) - (1 : Rat))) = N3.frac (2588578069258684727214054336443357) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (-370108162171 : Int) * (12324223302047085189438373888 : Int) = (-4365793530406395111945078125 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.lo) = N3.frac (-4365793530406395111945078125) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2588578069258684727214054336443357 : Int) * 12324223302047085189438373888 + (-4365793530406395111945078125 : Int) * 7887502913310134521240559288320000) * (7887502913310134521240559288320000 : Int) = (-205529790201408144430795663556643 : Int) * 7887502913310134521240559288320000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.lo)) = N3.frac (-205529790201408144430795663556643) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((239289660823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1959733594729 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1959733594729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-2641765264651297227439 : Int) * (-1959733594729 : Int) * (15775005826620269042481118576640000 : Int) = (5177156138525294750222062564569031 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) - (1 : Rat))) = N3.frac (5177156138525294750222062564569031) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (-370108162169 : Int) * (12324223302047085189438373888 : Int) = (-4365793530382803124647109375 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.hi) = N3.frac (-4365793530382803124647109375) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5177156138525294750222062564569031 : Int) * 12324223302047085189438373888 + (-4365793530382803124647109375 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (-411059580364693249326237435430969 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.hi)) = N3.frac (-411059580364693249326237435430969) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7887502913310134521240559288320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-28650689156 : Int) * 7887502913310134521240559288320000 ≤ (-205529790201408144430795663556643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5483035422160294649238314949804032 rfl
  have hInt80 : (-205529790201408144430795663556643 : Int) * 1099511627776 < ((-28650689156 : Int)+1) * 7887502913310134521240559288320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2404467491149839872002244338515967 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.lo))) = N3.frac (-28650689156) 1099511627776 := root129_rdn_cert (-28650689156 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-28650689152 : Int)-1) * 15775005826620269042481118576640000 < (-411059580364693249326237435430969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5557778619745542314874025914925055 rfl
  have hInt84 : (-411059580364693249326237435430969 : Int) * 1099511627776 ≤ (-28650689152 : Int) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10217227206874726727607092661714944 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.hi))) = N3.frac (-28650689152) 1099511627776 := root129_rup_cert (-28650689152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082E2.g.lo = N3.frac (-7162672289) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-28650689156 : Int) * 274877906944 = (-7162672289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.lo))) = q11EdgeS004G039082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082E2.g.hi = N3.frac (-223833509) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-28650689152 : Int) * 8589934592 = (-223833509 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E2AtanValue.hi))) = q11EdgeS004G039082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082E2.l.lo = N3.frac (239289660823) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (239289660823 : Int) * 2199023255552 = (239289660823 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.lo) = q11EdgeS004G039082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082E2.l.hi = N3.frac (119644830413) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (119644830413 : Int) * 1099511627776 = (119644830413 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E2LogValue.hi) = q11EdgeS004G039082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082E2.a.lo = N3.frac (-370108162171) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-370108162171 : Int) * 1099511627776 = (-370108162171 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082E2AtanValue.lo = q11EdgeS004G039082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082E2.a.hi = N3.frac (-370108162169) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-370108162169 : Int) * 1099511627776 = (-370108162169 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082E2AtanValue.hi = q11EdgeS004G039082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082E2_exact : edge (q11EdgeS004G039082X - 2) q11EdgeS004G039082Y = q11EdgeS004G039082E2 := by
  rw [q11EdgeS004G039082E2U_exact]
  exact q11EdgeS004G039082E2AtU_exact

end Li2Lean.P0.Q11Data
end
