/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082P07U : Rat := ((800143021774627094147 : Rat) / 625574010528052780625)
def q11EdgeS000G039082P07LogArgument : Rat := ((642110210675982359915737693660625201657609 : Rat) / 391342842648152291213302851625794375390625)
def q11EdgeS000G039082P07AtanArgument : Rat := ((800143021774627094147 : Rat) / 43374593731250000000)
theorem q11EdgeS000G039082P07U_exact : q11EdgeS000G039082X - pinnedEdge 7 = q11EdgeS000G039082P07U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (36 : Int) * 5004592084224422245000) * (625574010528052780625 : Int) = (800143021774627094147 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 7) = N3.frac (800143021774627094147) (625574010528052780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P07U = N3.frac (800143021774627094147) (625574010528052780625) := rfl
  have hInt9 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800143021774627094147 : Int) * 625574010528052780625 = (800143021774627094147 : Int) * 625574010528052780625 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 7) = q11EdgeS000G039082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P07LogArgument_exact : q11EdgeS000G039082P07U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P07LogArgument := by
  have hBridge1 : q11EdgeS000G039082P07U = N3.frac (800143021774627094147) (625574010528052780625) := rfl
  have hInt2 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800143021774627094147 : Int) * (800143021774627094147 : Int) * (391342842648152291213302851625794375390625 : Int) = (640228855294631368118511131160625201657609 : Int) * 625574010528052780625 * 625574010528052780625 := rfl
  have hBridge6 : (q11EdgeS000G039082P07U * q11EdgeS000G039082P07U) = N3.frac (640228855294631368118511131160625201657609) (391342842648152291213302851625794375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07U ^ 2) = (q11EdgeS000G039082P07U * q11EdgeS000G039082P07U) := pow_two q11EdgeS000G039082P07U
  have hBridge8 : (q11EdgeS000G039082P07U ^ 2) = N3.frac (640228855294631368118511131160625201657609) (391342842648152291213302851625794375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640228855294631368118511131160625201657609 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 391342842648152291213302851625794375390625) * (391342842648152291213302851625794375390625 : Int) = (642110210675982359915737693660625201657609 : Int) * 391342842648152291213302851625794375390625 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P07U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P07LogArgument = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := rfl
  have hInt23 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642110210675982359915737693660625201657609 : Int) * 391342842648152291213302851625794375390625 = (642110210675982359915737693660625201657609 : Int) * 391342842648152291213302851625794375390625 := rfl
  have hBridge26 : ((q11EdgeS000G039082P07U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P07AtanArgument_exact : q11EdgeS000G039082P07U / q11EdgeS000G039082Y = q11EdgeS000G039082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P07U = N3.frac (800143021774627094147) (625574010528052780625) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43374593731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800143021774627094147 : Int) * 1000918416844884449 * (43374593731250000000 : Int) = (800143021774627094147 : Int) * 625574010528052780625 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P07U / q11EdgeS000G039082Y) = N3.frac (800143021774627094147) (43374593731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P07AtanArgument = N3.frac (800143021774627094147) (43374593731250000000) := rfl
  have hInt10 : (43374593731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43374593731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800143021774627094147 : Int) * 43374593731250000000 = (800143021774627094147 : Int) * 43374593731250000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P07U / q11EdgeS000G039082Y) = q11EdgeS000G039082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P07LogK : Int := 1
def q11EdgeS000G039082P07LogDown : Rat := ((902032139101 : Rat) / 1099511627776)
def q11EdgeS000G039082P07LogUp : Rat := ((451016069551 : Rat) / 549755813888)
def q11EdgeS000G039082P07LogY : Rat := ((-197479488675 : Rat) / 2001543766877)
theorem q11EdgeS000G039082P07LogK_exact : logRed q11EdgeS000G039082P07LogArgument = q11EdgeS000G039082P07LogK := by
  have hBridge1 : q11EdgeS000G039082P07LogArgument = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := rfl
  have hInt2 : (391342842648152291213302851625794375390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42744532735078955356172189155895398348211 : Int) * 642110210675982359915737693660625201657609 + (70134669473039769537034508824418765069516 : Int) * 391342842648152291213302851625794375390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P07LogArgument.num = (642110210675982359915737693660625201657609 : Int) ∧ q11EdgeS000G039082P07LogArgument.den = (391342842648152291213302851625794375390625 : Nat) := N3.canonical hInt2 (-42744532735078955356172189155895398348211) (70134669473039769537034508824418765069516) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642110210675982359915737693660625201657609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642110210675982359915737693660625201657609 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642110210675982359915737693660625201657609 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391342842648152291213302851625794375390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391342842648152291213302851625794375390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391342842648152291213302851625794375390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642110210675982359915737693660625201657609 : Int) * 1 * (391342842648152291213302851625794375390625 : Int) = (642110210675982359915737693660625201657609 : Int) * 391342842648152291213302851625794375390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P07LogArgument / pow2z (0 : Int)) = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391342842648152291213302851625794375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391342842648152291213302851625794375390624 rfl
  have hInt41 : (4 : Int) * 391342842648152291213302851625794375390625 < (642110210675982359915737693660625201657609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360959261435337914894001674478698103410326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642110210675982359915737693660625201657609 : Int) - (Nat.log2 391342842648152291213302851625794375390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G039082P07LogDown_exact : rdn (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK) = q11EdgeS000G039082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogArgument = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := rfl
  have hInt10 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782685685296304582426605703251588750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642110210675982359915737693660625201657609 : Int) * 1 * (782685685296304582426605703251588750781250 : Int) = (642110210675982359915737693660625201657609 : Int) * 391342842648152291213302851625794375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK) = N3.frac (642110210675982359915737693660625201657609) (782685685296304582426605703251588750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782685685296304582426605703251588750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902032139101 : Int) * 782685685296304582426605703251588750781250 ≤ (642110210675982359915737693660625201657609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381932362114929917917019548446602583491334 rfl
  have hInt18 : (642110210675982359915737693660625201657609 : Int) * 1099511627776 < ((902032139101 : Int)+1) * 782685685296304582426605703251588750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400753323181374664509586154804986167289915 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK)) = N3.frac (902032139101) 1099511627776 := root129_rdn_cert (902032139101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P07LogDown = N3.frac (902032139101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902032139101 : Int) * 1099511627776 = (902032139101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK)) = q11EdgeS000G039082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P07LogUp_exact : rup (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK) = q11EdgeS000G039082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogArgument = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := rfl
  have hInt10 : (391342842648152291213302851625794375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782685685296304582426605703251588750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642110210675982359915737693660625201657609 : Int) * 1 * (782685685296304582426605703251588750781250 : Int) = (642110210675982359915737693660625201657609 : Int) * 391342842648152291213302851625794375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK) = N3.frac (642110210675982359915737693660625201657609) (782685685296304582426605703251588750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782685685296304582426605703251588750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902032139102 : Int)-1) * 782685685296304582426605703251588750781250 < (642110210675982359915737693660625201657609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381932362114929917917019548446602583491333 rfl
  have hInt18 : (642110210675982359915737693660625201657609 : Int) * 1099511627776 ≤ (902032139102 : Int) * 782685685296304582426605703251588750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400753323181374664509586154804986167289916 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK)) = N3.frac (902032139102) 1099511627776 := root129_rup_cert (902032139102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P07LogUp = N3.frac (451016069551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902032139102 : Int) * 549755813888 = (451016069551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P07LogArgument / pow2z q11EdgeS000G039082P07LogK)) = q11EdgeS000G039082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P07LogY_exact : logCoordinate q11EdgeS000G039082P07LogDown = q11EdgeS000G039082P07LogY := by
  have hBridge1 : q11EdgeS000G039082P07LogDown = N3.frac (902032139101) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902032139101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197479488675 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P07LogDown - (1 : Rat)) = N3.frac (-197479488675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902032139101 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001543766877 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P07LogDown + (1 : Rat)) = N3.frac (2001543766877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197479488675 : Int) * 1099511627776 * (2001543766877 : Int) = (-197479488675 : Int) * 1099511627776 * (2001543766877 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P07LogDown - (1 : Rat)) / (q11EdgeS000G039082P07LogDown + (1 : Rat))) = N3.frac (-197479488675) (2001543766877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P07LogDown = ((q11EdgeS000G039082P07LogDown - (1 : Rat)) / (q11EdgeS000G039082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P07LogDown = N3.frac (-197479488675) (2001543766877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt23 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197479488675 : Int) * 2001543766877 = (-197479488675 : Int) * 2001543766877 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P07LogDown = q11EdgeS000G039082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P07LogH0 : Rat := ((11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764 : Rat) / 11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139)
def q11EdgeS000G039082P07LogH1 : Rat := ((2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691 : Rat) / 8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073)
def q11EdgeS000G039082P07LogH2 : Rat := ((712222043179957275676223812628747670267167757648261598173275391980929740704 : Rat) / 3536333669069665382361837498274395045537843551457072908915734349381152812895)
def q11EdgeS000G039082P07LogH3 : Rat := ((177891345836629511225345623303040850866388421304551 : Rat) / 1235808248035192657485338796109171940357339121659357)
def q11EdgeS000G039082P07LogH4 : Rat := ((44418935293991930824965044 : Rat) / 396611567621692881710979771)
def q11EdgeS000G039082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P07LogP1 : Rat := ((38998148447339453255625 : Rat) / 4006177450724170522333129)
def q11EdgeS000G039082P07LogP2 : Rat := ((1520855582320724608716477604041504411594140625 : Rat) / 16049457766690813733575828520898336887757650930641)
def q11EdgeS000G039082P07LogP3 : Rat := ((59310551766308506434085408898699338767827972339281790406330322265625 : Rat) / 64296975801266643315669772695898091737051700935583143798467897261475505689)
def q11EdgeS000G039082P07LogP4 : Rat := ((2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625 : Rat) / 257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881)
def q11EdgeS000G039082P07LogP5 : Rat := ((90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625 : Rat) / 1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649)
def q11EdgeS000G039082P07LogP6 : Rat := ((3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625 : Rat) / 4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721)
theorem q11EdgeS000G039082P07LogH6_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 6 0 = q11EdgeS000G039082P07LogH6 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P07LogH5_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 5 1 = q11EdgeS000G039082P07LogH5 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38998148447339453255625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4006177450724170522333129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH6)) = q11EdgeS000G039082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 5 0 q11EdgeS000G039082P07LogH6 q11EdgeS000G039082P07LogH5 q11EdgeS000G039082P07LogH6_exact hBridge32
theorem q11EdgeS000G039082P07LogH4_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 4 2 = q11EdgeS000G039082P07LogH4 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH4 = N3.frac (44418935293991930824965044) (396611567621692881710979771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44067951957965875745664419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38998148447339453255625 : Int) * (1 : Int) * (44067951957965875745664419 : Int) = (38998148447339453255625 : Int) * 4006177450724170522333129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH5) = N3.frac (38998148447339453255625) (44067951957965875745664419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44067951957965875745664419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396611567621692881710979771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44067951957965875745664419 + (38998148447339453255625 : Int) * 9) * (396611567621692881710979771 : Int) = (44418935293991930824965044 : Int) * 9 * 44067951957965875745664419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH5)) = N3.frac (44418935293991930824965044) (396611567621692881710979771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396611567621692881710979771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396611567621692881710979771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44418935293991930824965044 : Int) * 396611567621692881710979771 = (44418935293991930824965044 : Int) * 396611567621692881710979771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH5)) = q11EdgeS000G039082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 4 1 q11EdgeS000G039082P07LogH5 q11EdgeS000G039082P07LogH4 q11EdgeS000G039082P07LogH5_exact hBridge32
theorem q11EdgeS000G039082P07LogH3_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 3 3 = q11EdgeS000G039082P07LogH3 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH3 = N3.frac (177891345836629511225345623303040850866388421304551) (1235808248035192657485338796109171940357339121659357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P07LogH4 = N3.frac (44418935293991930824965044) (396611567621692881710979771) := rfl
  have hInt19 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396611567621692881710979771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176544035433598951069334113729881705765334160237051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38998148447339453255625 : Int) * (44418935293991930824965044 : Int) * (176544035433598951069334113729881705765334160237051 : Int) = (192472914718651450858787081879877871579180152500 : Int) * 4006177450724170522333129 * 396611567621692881710979771 := rfl
  have hBridge23 : ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH4) = N3.frac (192472914718651450858787081879877871579180152500) (176544035433598951069334113729881705765334160237051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176544035433598951069334113729881705765334160237051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1235808248035192657485338796109171940357339121659357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176544035433598951069334113729881705765334160237051 + (192472914718651450858787081879877871579180152500 : Int) * 7) * (1235808248035192657485338796109171940357339121659357 : Int) = (177891345836629511225345623303040850866388421304551 : Int) * 7 * 176544035433598951069334113729881705765334160237051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH4)) = N3.frac (177891345836629511225345623303040850866388421304551) (1235808248035192657485338796109171940357339121659357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1235808248035192657485338796109171940357339121659357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1235808248035192657485338796109171940357339121659357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177891345836629511225345623303040850866388421304551 : Int) * 1235808248035192657485338796109171940357339121659357 = (177891345836629511225345623303040850866388421304551 : Int) * 1235808248035192657485338796109171940357339121659357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH4)) = q11EdgeS000G039082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 3 2 q11EdgeS000G039082P07LogH4 q11EdgeS000G039082P07LogH3 q11EdgeS000G039082P07LogH4_exact hBridge32
theorem q11EdgeS000G039082P07LogH2_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 2 4 = q11EdgeS000G039082P07LogH2 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH2 = N3.frac (712222043179957275676223812628747670267167757648261598173275391980929740704) (3536333669069665382361837498274395045537843551457072908915734349381152812895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P07LogH3 = N3.frac (177891345836629511225345623303040850866388421304551) (1235808248035192657485338796109171940357339121659357) := rfl
  have hInt19 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1235808248035192657485338796109171940357339121659357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707266733813933076472367499654879009107568710291414581783146869876230562579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38998148447339453255625 : Int) * (177891345836629511225345623303040850866388421304551 : Int) * (707266733813933076472367499654879009107568710291414581783146869876230562579 : Int) = (991061873204839840771262594773732231919809471369403278025704420939835625 : Int) * 4006177450724170522333129 * 1235808248035192657485338796109171940357339121659357 := rfl
  have hBridge23 : ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH3) = N3.frac (991061873204839840771262594773732231919809471369403278025704420939835625) (707266733813933076472367499654879009107568710291414581783146869876230562579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707266733813933076472367499654879009107568710291414581783146869876230562579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3536333669069665382361837498274395045537843551457072908915734349381152812895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 707266733813933076472367499654879009107568710291414581783146869876230562579 + (991061873204839840771262594773732231919809471369403278025704420939835625 : Int) * 5) * (3536333669069665382361837498274395045537843551457072908915734349381152812895 : Int) = (712222043179957275676223812628747670267167757648261598173275391980929740704 : Int) * 5 * 707266733813933076472367499654879009107568710291414581783146869876230562579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH3)) = N3.frac (712222043179957275676223812628747670267167757648261598173275391980929740704) (3536333669069665382361837498274395045537843551457072908915734349381152812895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3536333669069665382361837498274395045537843551457072908915734349381152812895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3536333669069665382361837498274395045537843551457072908915734349381152812895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (712222043179957275676223812628747670267167757648261598173275391980929740704 : Int) * 3536333669069665382361837498274395045537843551457072908915734349381152812895 = (712222043179957275676223812628747670267167757648261598173275391980929740704 : Int) * 3536333669069665382361837498274395045537843551457072908915734349381152812895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH3)) = q11EdgeS000G039082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 2 3 q11EdgeS000G039082P07LogH3 q11EdgeS000G039082P07LogH2 q11EdgeS000G039082P07LogH3_exact hBridge32
theorem q11EdgeS000G039082P07LogH1_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 1 5 = q11EdgeS000G039082P07LogH1 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH1 = N3.frac (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691) (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P07LogH2 = N3.frac (712222043179957275676223812628747670267167757648261598173275391980929740704) (3536333669069665382361837498274395045537843551457072908915734349381152812895) := rfl
  have hInt19 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3536333669069665382361837498274395045537843551457072908915734349381152812895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2833436040652712906827606251861021071398158256159849002648419506835220978580577539060186907319379691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38998148447339453255625 : Int) * (712222043179957275676223812628747670267167757648261598173275391980929740704 : Int) * (2833436040652712906827606251861021071398158256159849002648419506835220978580577539060186907319379691 : Int) = (5555068193479876772644880875653782948277478949831569905186518231561199061145886981016871975892000 : Int) * 4006177450724170522333129 * 3536333669069665382361837498274395045537843551457072908915734349381152812895 := rfl
  have hBridge23 : ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH2) = N3.frac (5555068193479876772644880875653782948277478949831569905186518231561199061145886981016871975892000) (2833436040652712906827606251861021071398158256159849002648419506835220978580577539060186907319379691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2833436040652712906827606251861021071398158256159849002648419506835220978580577539060186907319379691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2833436040652712906827606251861021071398158256159849002648419506835220978580577539060186907319379691 + (5555068193479876772644880875653782948277478949831569905186518231561199061145886981016871975892000 : Int) * 3) * (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 : Int) = (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691 : Int) * 3 * 2833436040652712906827606251861021071398158256159849002648419506835220978580577539060186907319379691 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH2)) = N3.frac (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691) (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691 : Int) * 8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 = (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691 : Int) * 8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH2)) = q11EdgeS000G039082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 1 4 q11EdgeS000G039082P07LogH2 q11EdgeS000G039082P07LogH1 q11EdgeS000G039082P07LogH2_exact hBridge32
theorem q11EdgeS000G039082P07LogH0_exact : hsum (q11EdgeS000G039082P07LogY ^ 2) 0 6 = q11EdgeS000G039082P07LogH0 := by
  have hBridge1 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt2 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge6 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge8 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P07LogH0 = N3.frac (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764) (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P07LogH1 = N3.frac (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691) (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073) := rfl
  have hInt19 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38998148447339453255625 : Int) * (2850101245233152537145540894487982420242990693009343712363979061529904575764015200003237523247055691 : Int) * (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) = (37049557150516503305317248529422595027749336369069013782381707129616513944268427170676443747850791927033512184168544670625 : Int) * 4006177450724170522333129 * 8500308121958138720482818755583063214194474768479547007945258520505662935741732617180560721958139073 := rfl
  have hBridge23 : ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH1) = N3.frac (37049557150516503305317248529422595027749336369069013782381707129616513944268427170676443747850791927033512184168544670625) (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 + (37049557150516503305317248529422595027749336369069013782381707129616513944268427170676443747850791927033512184168544670625 : Int) * 1) * (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) = (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764 : Int) * 1 * 11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH1)) = N3.frac (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764) (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764 : Int) * 11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 = (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764 : Int) * 11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P07LogY ^ 2) * q11EdgeS000G039082P07LogH1)) = q11EdgeS000G039082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 0 5 q11EdgeS000G039082P07LogH1 q11EdgeS000G039082P07LogH0 q11EdgeS000G039082P07LogH1_exact hBridge32
theorem q11EdgeS000G039082P07LogP0_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P07LogP0 := by
  have hBridge1 : q11EdgeS000G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P07LogP1_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P07LogP1 := by
  have hBridge1 : q11EdgeS000G039082P07LogP1 = N3.frac (38998148447339453255625) (4006177450724170522333129) := rfl
  have hBridge2 : q11EdgeS000G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt4 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge8 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge10 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38998148447339453255625 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 1 * 4006177450724170522333129 := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogP0 * (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38998148447339453255625 : Int) * 4006177450724170522333129 = (38998148447339453255625 : Int) * 4006177450724170522333129 := rfl
  have hBridge19 : (q11EdgeS000G039082P07LogP0 * (q11EdgeS000G039082P07LogY ^ 2)) = q11EdgeS000G039082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 0 q11EdgeS000G039082P07LogP0 q11EdgeS000G039082P07LogP1 q11EdgeS000G039082P07LogP0_exact hBridge19
theorem q11EdgeS000G039082P07LogP2_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P07LogP2 := by
  have hBridge1 : q11EdgeS000G039082P07LogP2 = N3.frac (1520855582320724608716477604041504411594140625) (16049457766690813733575828520898336887757650930641) := rfl
  have hBridge2 : q11EdgeS000G039082P07LogP1 = N3.frac (38998148447339453255625) (4006177450724170522333129) := rfl
  have hBridge3 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt4 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge8 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge10 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge9.trans hBridge8
  have hInt11 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16049457766690813733575828520898336887757650930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38998148447339453255625 : Int) * (38998148447339453255625 : Int) * (16049457766690813733575828520898336887757650930641 : Int) = (1520855582320724608716477604041504411594140625 : Int) * 4006177450724170522333129 * 4006177450724170522333129 := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogP1 * (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (1520855582320724608716477604041504411594140625) (16049457766690813733575828520898336887757650930641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16049457766690813733575828520898336887757650930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16049457766690813733575828520898336887757650930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1520855582320724608716477604041504411594140625 : Int) * 16049457766690813733575828520898336887757650930641 = (1520855582320724608716477604041504411594140625 : Int) * 16049457766690813733575828520898336887757650930641 := rfl
  have hBridge19 : (q11EdgeS000G039082P07LogP1 * (q11EdgeS000G039082P07LogY ^ 2)) = q11EdgeS000G039082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 1 q11EdgeS000G039082P07LogP1 q11EdgeS000G039082P07LogP2 q11EdgeS000G039082P07LogP1_exact hBridge19
theorem q11EdgeS000G039082P07LogP3_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P07LogP3 := by
  have hBridge1 : q11EdgeS000G039082P07LogP3 = N3.frac (59310551766308506434085408898699338767827972339281790406330322265625) (64296975801266643315669772695898091737051700935583143798467897261475505689) := rfl
  have hBridge2 : q11EdgeS000G039082P07LogP2 = N3.frac (1520855582320724608716477604041504411594140625) (16049457766690813733575828520898336887757650930641) := rfl
  have hBridge3 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt4 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge8 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge10 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge9.trans hBridge8
  have hInt11 : (16049457766690813733575828520898336887757650930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64296975801266643315669772695898091737051700935583143798467897261475505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1520855582320724608716477604041504411594140625 : Int) * (38998148447339453255625 : Int) * (64296975801266643315669772695898091737051700935583143798467897261475505689 : Int) = (59310551766308506434085408898699338767827972339281790406330322265625 : Int) * 16049457766690813733575828520898336887757650930641 * 4006177450724170522333129 := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogP2 * (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (59310551766308506434085408898699338767827972339281790406330322265625) (64296975801266643315669772695898091737051700935583143798467897261475505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64296975801266643315669772695898091737051700935583143798467897261475505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64296975801266643315669772695898091737051700935583143798467897261475505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59310551766308506434085408898699338767827972339281790406330322265625 : Int) * 64296975801266643315669772695898091737051700935583143798467897261475505689 = (59310551766308506434085408898699338767827972339281790406330322265625 : Int) * 64296975801266643315669772695898091737051700935583143798467897261475505689 := rfl
  have hBridge19 : (q11EdgeS000G039082P07LogP2 * (q11EdgeS000G039082P07LogY ^ 2)) = q11EdgeS000G039082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 2 q11EdgeS000G039082P07LogP2 q11EdgeS000G039082P07LogP3 q11EdgeS000G039082P07LogP2_exact hBridge19
theorem q11EdgeS000G039082P07LogP4_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P07LogP4 := by
  have hBridge1 : q11EdgeS000G039082P07LogP4 = N3.frac (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625) (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881) := rfl
  have hBridge2 : q11EdgeS000G039082P07LogP3 = N3.frac (59310551766308506434085408898699338767827972339281790406330322265625) (64296975801266643315669772695898091737051700935583143798467897261475505689) := rfl
  have hBridge3 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt4 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge8 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge10 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge9.trans hBridge8
  have hInt11 : (64296975801266643315669772695898091737051700935583143798467897261475505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59310551766308506434085408898699338767827972339281790406330322265625 : Int) * (38998148447339453255625 : Int) * (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 : Int) = (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625 : Int) * 64296975801266643315669772695898091737051700935583143798467897261475505689 * 4006177450724170522333129 := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogP3 * (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625) (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625 : Int) * 257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 = (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625 : Int) * 257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 := rfl
  have hBridge19 : (q11EdgeS000G039082P07LogP3 * (q11EdgeS000G039082P07LogY ^ 2)) = q11EdgeS000G039082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 3 q11EdgeS000G039082P07LogP3 q11EdgeS000G039082P07LogP4 q11EdgeS000G039082P07LogP3_exact hBridge19
theorem q11EdgeS000G039082P07LogP5_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P07LogP5 := by
  have hBridge1 : q11EdgeS000G039082P07LogP5 = N3.frac (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625) (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649) := rfl
  have hBridge2 : q11EdgeS000G039082P07LogP4 = N3.frac (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625) (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881) := rfl
  have hBridge3 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt4 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge8 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge10 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge9.trans hBridge8
  have hInt11 : (257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2313001702276110347005305913605353150008470169419095092850522007059900834736596832275390625 : Int) * (38998148447339453255625 : Int) * (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 : Int) = (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625 : Int) * 257585094604792082438873295623729188308923477832713545695310864257747361689143412641835173392670881 * 4006177450724170522333129 := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogP4 * (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625) (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625 : Int) * 1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 = (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625 : Int) * 1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 := rfl
  have hBridge19 : (q11EdgeS000G039082P07LogP4 * (q11EdgeS000G039082P07LogY ^ 2)) = q11EdgeS000G039082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 4 q11EdgeS000G039082P07LogP4 q11EdgeS000G039082P07LogP5 q11EdgeS000G039082P07LogP4_exact hBridge19
theorem q11EdgeS000G039082P07LogP6_exact : (q11EdgeS000G039082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P07LogP6 := by
  have hBridge1 : q11EdgeS000G039082P07LogP6 = N3.frac (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625) (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721) := rfl
  have hBridge2 : q11EdgeS000G039082P07LogP5 = N3.frac (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625) (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649) := rfl
  have hBridge3 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hInt4 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge8 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge10 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge9.trans hBridge8
  have hInt11 : (1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90202783744312605052369394545381218679411781082575334382728912757071966130934209981406637262711052799224853515625 : Int) * (38998148447339453255625 : Int) * (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 : Int) = (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625 : Int) * 1031931597648370235110335931356793248324488574651138572046433921438976620481777511899633905980399911197526342345096939916649 * 4006177450724170522333129 := rfl
  have hBridge15 : (q11EdgeS000G039082P07LogP5 * (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625) (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625 : Int) * 4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 = (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625 : Int) * 4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 := rfl
  have hBridge19 : (q11EdgeS000G039082P07LogP5 * (q11EdgeS000G039082P07LogY ^ 2)) = q11EdgeS000G039082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07LogY ^ 2) 5 q11EdgeS000G039082P07LogP5 q11EdgeS000G039082P07LogP6 q11EdgeS000G039082P07LogP5_exact hBridge19
def q11EdgeS000G039082P07LogPositive : QI := ⟨((544451709837 : Rat) / 1099511627776), ((34028231865 : Rat) / 68719476736)⟩
theorem q11EdgeS000G039082P07LogPositive_exact : logPos q11EdgeS000G039082P07LogArgument q11EdgeS000G039082P07LogK = q11EdgeS000G039082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P07LogArgument q11EdgeS000G039082P07LogK q11EdgeS000G039082P07LogDown q11EdgeS000G039082P07LogUp q11EdgeS000G039082P07LogY q11EdgeS000G039082P07LogH0 q11EdgeS000G039082P07LogP6 q11EdgeS000G039082P07LogPositive
    q11EdgeS000G039082P07LogDown_exact q11EdgeS000G039082P07LogUp_exact q11EdgeS000G039082P07LogY_exact q11EdgeS000G039082P07LogH0_exact q11EdgeS000G039082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07LogDown = N3.frac (902032139101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P07LogUp = N3.frac (451016069551) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082P07LogY = N3.frac (-197479488675) (2001543766877) := rfl
  have hBridge7 : q11EdgeS000G039082P07LogH0 = N3.frac (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764) (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139) := rfl
  have hBridge8 : q11EdgeS000G039082P07LogP6 = N3.frac (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625) (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902032139101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902032139100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001543766877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001543766876 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197479488675 : Int) * 1 < (0 : Int) * 2001543766877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197479488674 rfl
  have hBridge16 : q11EdgeS000G039082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082P07LogY) = N3.frac (197479488675) (2001543766877) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197479488675) (2001543766877))
  have hInt18 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197479488675 : Int) * (11388297131282589089519012493454148326597123657531593306293154842958359339243821058066649409532249815099823277980234883753764 : Int) * (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) = (-2248955094364655040328348388898261996094006882615084858784824878040016726630780643700199409464919364408276395018399171600091379326622700 : Int) * 2001543766877 * 11351247574132072586213695244924725731569374321162524292510773135828742825299552630895972965784399023172789765796066339083139 := rfl
  have hBridge22 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0) = N3.frac (-2248955094364655040328348388898261996094006882615084858784824878040016726630780643700199409464919364408276395018399171600091379326622700) (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2248955094364655040328348388898261996094006882615084858784824878040016726630780643700199409464919364408276395018399171600091379326622700 : Int) * (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) = (-4497910188729310080656696777796523992188013765230169717569649756080033453261561287400398818929838728816552790036798343200182758653245400 : Int) * 1 * 22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) = N3.frac (-4497910188729310080656696777796523992188013765230169717569649756080033453261561287400398818929838728816552790036798343200182758653245400) (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8274584282717345842418144198405299031820848347762264943844423198768102335193812448158144275359671364182145775535979843884185640753808449310376039889753866146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197479488675 : Int) * (3517741550823961092414028598923040458864009712786395647566785236874744913443533233291130502443163228467636429220541729986667633056640625 : Int) * (8274584282717345842418144198405299031820848347762264943844423198768102335193812448158144275359671364182145775535979843884185640753808449310376039889753866146317 : Int) = (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * 2001543766877 * 4134101097188668309231306656928451642807892643912210658666863470982059490545532380304549572278791424285870797409918417220204411384172141318271364721 := rfl
  have hBridge32 : ((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) = N3.frac (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875) (8274584282717345842418144198405299031820848347762264943844423198768102335193812448158144275359671364182145775535979843884185640753808449310376039889753866146317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001543766877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197479488675 : Int) * (-197479488675 : Int) * (4006177450724170522333129 : Int) = (38998148447339453255625 : Int) * 2001543766877 * 2001543766877 := rfl
  have hBridge37 : (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) = N3.frac (38998148447339453255625) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082P07LogY ^ 2) = (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogY) := pow_two q11EdgeS000G039082P07LogY
  have hBridge39 : (q11EdgeS000G039082P07LogY ^ 2) = N3.frac (38998148447339453255625) (4006177450724170522333129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4006177450724170522333129 - (38998148447339453255625 : Int) * 1) * (4006177450724170522333129 : Int) = (3967179302276831069077504 : Int) * 1 * 4006177450724170522333129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2)) = N3.frac (3967179302276831069077504) (4006177450724170522333129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8274584282717345842418144198405299031820848347762264943844423198768102335193812448158144275359671364182145775535979843884185640753808449310376039889753866146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4006177450724170522333129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8194035312990829680534719311313752784047885957387793759526270123288964859206985315171361613354376245176131311022445071794964320561608290568134170878412631048192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3967179302276831069077504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * 4006177450724170522333129 * (8194035312990829680534719311313752784047885957387793759526270123288964859206985315171361613354376245176131311022445071794964320561608290568134170878412631048192 : Int) = (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * 8274584282717345842418144198405299031820848347762264943844423198768102335193812448158144275359671364182145775535979843884185640753808449310376039889753866146317 * (3967179302276831069077504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))) = N3.frac (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875) (8194035312990829680534719311313752784047885957387793759526270123288964859206985315171361613354376245176131311022445071794964320561608290568134170878412631048192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8194035312990829680534719311313752784047885957387793759526270123288964859206985315171361613354376245176131311022445071794964320561608290568134170878412631048192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * (4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 : Int) = (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * 1 * 8194035312990829680534719311313752784047885957387793759526270123288964859206985315171361613354376245176131311022445071794964320561608290568134170878412631048192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2)))) = N3.frac (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875) (4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G039082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G039082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G039082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451016069551 : Int) * 1099511627776 - (902032139101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G039082P07LogUp - q11EdgeS000G039082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902032139101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902032139101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902032139101 : Int) = (1 : Int) * 1099511627776 * (902032139101 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082P07LogUp - q11EdgeS000G039082P07LogDown) / q11EdgeS000G039082P07LogDown) = N3.frac (1) (902032139101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4497910188729310080656696777796523992188013765230169717569649756080033453261561287400398818929838728816552790036798343200182758653245400 : Int) * 4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 - (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * 22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903) * (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) = (-8922008102121138459271088049522352779106324500650477754401565695510100411305703885534167767623030059953579081329962781549448541941568956861897521561317422381425 : Int) * 22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 * 4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) = N3.frac (-8922008102121138459271088049522352779106324500650477754401565695510100411305703885534167767623030059953579081329962781549448541941568956861897521561317422381425) (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8922008102121138459271088049522352779106324500650477754401565695510100411305703885534167767623030059953579081329962781549448541941568956861897521561317422381425 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056) * (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 : Int) = (10641188863861124910207128888994891640829985729221347221399077317886803111607023247542800365315574464263902630560901366249271415479899347906148424994960550203478489647638853851 : Int) * 45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogK : Rat) * L2.lo)) = N3.frac (10641188863861124910207128888994891640829985729221347221399077317886803111607023247542800365315574464263902630560901366249271415479899347906148424994960550203478489647638853851) (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4497910188729310080656696777796523992188013765230169717569649756080033453261561287400398818929838728816552790036798343200182758653245400 : Int) * 4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 + (694681802747517361468016789112148685492802009441291021977734256491563380527886076395701939035171712607351045828275409644267038743197917938232421875 : Int) * 22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903) * (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) = (-8922008102105855459610642667570056409745857229569636110193857293026590257662889491162554273942324617294805303652601058541226482929395082009547167366676309100175 : Int) * 22720018828281716868109346919412338657081455035629673650158032262390239485717354108746441341466063455880904839880253232917449200537386903 * 4097017656495414840267359655656876392023942978693896879763135061644482429603492657585680806677188122588065655511222535897482160280804145284067085439206315524096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) = N3.frac (-8922008102105855459610642667570056409745857229569636110193857293026590257662889491162554273942324617294805303652601058541226482929395082009547167366676309100175) (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902032139101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8922008102105855459610642667570056409745857229569636110193857293026590257662889491162554273942324617294805303652601058541226482929395082009547167366676309100175 : Int) * 902032139101 + (1 : Int) * 45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056) * (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) = (-8922008102055893609840671870092546680276010526429262909202561823922164430437965858839603159704005414418399998699324015260241495183306779937713863111350242264719 : Int) * 45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 * 902032139101 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogUp - q11EdgeS000G039082P07LogDown) / q11EdgeS000G039082P07LogDown)) = N3.frac (-8922008102055893609840671870092546680276010526429262909202561823922164430437965858839603159704005414418399998699324015260241495183306779937713863111350242264719) (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8922008102055893609840671870092546680276010526429262909202561823922164430437965858839603159704005414418399998699324015260241495183306779937713863111350242264719 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056) * (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 : Int) = (10641188863892236078818409031612716034137316304417346598416702766282326586560261025430456536468005506347939253325530651888879688494390250243726226800960318324640302401235765029 : Int) * 45067194221449563242940956212225640312263372765632865677394485678089306725638419233442488873449069348468722210623447894872303763088845598124737939831269470765056 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogUp - q11EdgeS000G039082P07LogDown) / q11EdgeS000G039082P07LogDown)) + ((q11EdgeS000G039082P07LogK : Rat) * L2.hi)) = N3.frac (10641188863892236078818409031612716034137316304417346598416702766282326586560261025430456536468005506347939253325530651888879688494390250243726226800960318324640302401235765029) (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544451709837 : Int) * 21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 ≤ (10641188863861124910207128888994891640829985729221347221399077317886803111607023247542800365315574464263902630560901366249271415479899347906148424994960550203478489647638853851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15451715039093218658741725120115924891577494214043729979425428157573394368483829791386145659916716034834688207951558005759793684997687320041149290514125433877360872695976165376 rfl
  have hInt115 : (10641188863861124910207128888994891640829985729221347221399077317886803111607023247542800365315574464263902630560901366249271415479899347906148424994960550203478489647638853851 : Int) * 1099511627776 < ((544451709837 : Int)+1) * 21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6037997781651087544595446535646576020260738191443743354598279078759168424121770200146413197738365403453391154261313495625086267952239818346882640328879494122639127304023834623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogK : Rat) * L2.lo))) = N3.frac (544451709837) 1099511627776 := root129_rdn_cert (544451709837 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544451709840 : Int)-1) * 21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 < (10641188863892236078818409031612716034137316304417346598416702766282326586560261025430456536468005506347939253325530651888879688494390250243726226800960318324640302401235765029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679381039406833256936910365653604034988674670800064319021917102362703430106605409542136846017619638993732654331568564149140244231045360023803038805293510875617480984445845503 rfl
  have hInt119 : (10641188863892236078818409031612716034137316304417346598416702766282326586560261025430456536468005506347939253325530651888879688494390250243726226800960318324640302401235765029 : Int) * 1099511627776 ≤ (544451709840 : Int) * 21489712820744306203337171655762500911838232405487473334023707236332562792605599991532558857655081438288079362212871501384879952949927138388031930843004928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14810331781337472946400261290108896876849557734687409015001790133969859362498994581990422011637461799294346707881302937235739708718881778364228892037711417124382519015554154496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogUp - q11EdgeS000G039082P07LogDown) / q11EdgeS000G039082P07LogDown)) + ((q11EdgeS000G039082P07LogK : Rat) * L2.hi))) = N3.frac (544451709840) 1099511627776 := root129_rup_cert (544451709840 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082P07LogPositive.lo = N3.frac (544451709837) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G039082P07LogPositive.hi = N3.frac (34028231865) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544451709837 : Int) * 1099511627776 = (544451709837 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogK : Rat) * L2.lo))) = q11EdgeS000G039082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544451709840 : Int) * 68719476736 = (34028231865 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082P07LogY * q11EdgeS000G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P07LogY) * q11EdgeS000G039082P07LogP6) / ((1 : Rat) - (q11EdgeS000G039082P07LogY ^ 2))))) + ((q11EdgeS000G039082P07LogUp - q11EdgeS000G039082P07LogDown) / q11EdgeS000G039082P07LogDown)) + ((q11EdgeS000G039082P07LogK : Rat) * L2.hi))) = q11EdgeS000G039082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082P07LogValue : QI := ⟨((544451709837 : Rat) / 1099511627776), ((34028231865 : Rat) / 68719476736)⟩
theorem q11EdgeS000G039082P07LogValue_exact : logI q11EdgeS000G039082P07LogArgument = q11EdgeS000G039082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P07LogArgument q11EdgeS000G039082P07LogK q11EdgeS000G039082P07LogPositive q11EdgeS000G039082P07LogValue q11EdgeS000G039082P07LogK_exact q11EdgeS000G039082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07LogArgument = N3.frac (642110210675982359915737693660625201657609) (391342842648152291213302851625794375390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391342842648152291213302851625794375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391342842648152291213302851625794375390624 rfl
  have hInt7 : (0 : Int) * 391342842648152291213302851625794375390625 < (642110210675982359915737693660625201657609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642110210675982359915737693660625201657608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P07LogPositive.lo = N3.frac (544451709837) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G039082P07LogPositive.hi = N3.frac (34028231865) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G039082P07LogValue.lo = N3.frac (544451709837) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G039082P07LogValue.hi = N3.frac (34028231865) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544451709837 : Int) * 1099511627776 = (544451709837 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G039082P07LogPositive.lo = q11EdgeS000G039082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34028231865 : Int) * 68719476736 = (34028231865 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G039082P07LogPositive.hi = q11EdgeS000G039082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P07AtanMagnitude : Rat := ((800143021774627094147 : Rat) / 43374593731250000000)
def q11EdgeS000G039082P07AtanReduced : Rat := ((43374593731250000000 : Rat) / 800143021774627094147)
def q11EdgeS000G039082P07AtanRatio : Rat := ((43374593731250000000 : Rat) / 800143021774627094147)
def q11EdgeS000G039082P07AtanDown : Rat := ((29801466025 : Rat) / 549755813888)
def q11EdgeS000G039082P07AtanUp : Rat := ((59602932051 : Rat) / 1099511627776)
def q11EdgeS000G039082P07AtanIndex : Nat := 0
theorem q11EdgeS000G039082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P07AtanArgument = q11EdgeS000G039082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P07AtanArgument = N3.frac (800143021774627094147) (43374593731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43374593731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43374593731249999999 rfl
  have hInt5 : (0 : Int) * 43374593731250000000 ≤ (800143021774627094147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800143021774627094147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P07AtanMagnitude = N3.frac (800143021774627094147) (43374593731250000000) := rfl
  have hInt8 : (43374593731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43374593731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800143021774627094147 : Int) * 43374593731250000000 = (800143021774627094147 : Int) * 43374593731250000000 := rfl
  have hBridge11 : q11EdgeS000G039082P07AtanArgument = q11EdgeS000G039082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P07AtanMagnitude = q11EdgeS000G039082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P07AtanMagnitude = N3.frac (800143021774627094147) (43374593731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43374593731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43374593731249999999 rfl
  have hInt5 : (1 : Int) * 43374593731250000000 < (800143021774627094147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756768428043377094146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (43374593731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 43374593731250000000 * (800143021774627094147 : Int) = (43374593731250000000 : Int) * 1 * (800143021774627094147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P07AtanMagnitude) = N3.frac (43374593731250000000) (800143021774627094147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P07AtanReduced = N3.frac (43374593731250000000) (800143021774627094147) := rfl
  have hInt14 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (43374593731250000000 : Int) * 800143021774627094147 = (43374593731250000000 : Int) * 800143021774627094147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P07AtanMagnitude) = q11EdgeS000G039082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P07AtanIndex_exact : atIdx q11EdgeS000G039082P07AtanReduced = q11EdgeS000G039082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P07AtanReduced = N3.frac (43374593731250000000) (800143021774627094147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800143021774627094147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800143021774627094146 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (43374593731250000000 : Int) * 8 < (1 : Int) * 800143021774627094147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453146271924627094146 rfl
  have hBridge13 : q11EdgeS000G039082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P07AtanIndex]
theorem q11EdgeS000G039082P07AtanRatio_exact : (q11EdgeS000G039082P07AtanReduced - (q11EdgeS000G039082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P07AtanReduced * ((q11EdgeS000G039082P07AtanIndex : Rat) / 4)) = q11EdgeS000G039082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P07AtanReduced = N3.frac (43374593731250000000) (800143021774627094147) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((43374593731250000000 : Int) * 1 - (0 : Int) * 800143021774627094147) * (800143021774627094147 : Int) = (43374593731250000000 : Int) * 800143021774627094147 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P07AtanReduced - ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (43374593731250000000) (800143021774627094147) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43374593731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800143021774627094147 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P07AtanReduced * ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P07AtanReduced * ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (43374593731250000000 : Int) * 1 * (800143021774627094147 : Int) = (43374593731250000000 : Int) * 800143021774627094147 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P07AtanReduced - ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P07AtanReduced * ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (43374593731250000000) (800143021774627094147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P07AtanRatio = N3.frac (43374593731250000000) (800143021774627094147) := rfl
  have hInt35 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800143021774627094147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (43374593731250000000 : Int) * 800143021774627094147 = (43374593731250000000 : Int) * 800143021774627094147 := rfl
  have hBridge38 : ((q11EdgeS000G039082P07AtanReduced - ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P07AtanReduced * ((q11EdgeS000G039082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P07AtanDown_exact : rdn q11EdgeS000G039082P07AtanRatio = q11EdgeS000G039082P07AtanDown := by
  have hBridge1 : q11EdgeS000G039082P07AtanRatio = N3.frac (43374593731250000000) (800143021774627094147) := rfl
  have hInt2 : 0 < (800143021774627094147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59602932050 : Int) * 800143021774627094147 ≤ (43374593731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454603872667406288650 rfl
  have hInt4 : (43374593731250000000 : Int) * 1099511627776 < ((59602932050 : Int)+1) * 800143021774627094147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345539149107220805496 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P07AtanRatio) = N3.frac (59602932050) 1099511627776 := root129_rdn_cert (59602932050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59602932050 : Int) * 549755813888 = (29801466025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P07AtanRatio) = q11EdgeS000G039082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P07AtanUp_exact : rup q11EdgeS000G039082P07AtanRatio = q11EdgeS000G039082P07AtanUp := by
  have hBridge1 : q11EdgeS000G039082P07AtanRatio = N3.frac (43374593731250000000) (800143021774627094147) := rfl
  have hInt2 : 0 < (800143021774627094147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59602932051 : Int)-1) * 800143021774627094147 < (43374593731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454603872667406288649 rfl
  have hInt4 : (43374593731250000000 : Int) * 1099511627776 ≤ (59602932051 : Int) * 800143021774627094147 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345539149107220805497 rfl
  have hBridge5 : (rup q11EdgeS000G039082P07AtanRatio) = N3.frac (59602932051) 1099511627776 := root129_rup_cert (59602932051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P07AtanUp = N3.frac (59602932051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59602932051 : Int) * 1099511627776 = (59602932051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P07AtanRatio) = q11EdgeS000G039082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P07AtanH0 : Rat := ((1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G039082P07AtanH1 : Rat := ((1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G039082P07AtanH2 : Rat := ((19091575570120203775350892380957657307907914060013954489331109322223651637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G039082P07AtanH3 : Rat := ((9022422731249034341737632344792528813379780139039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G039082P07AtanH4 : Rat := ((3316552857545077166736359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G039082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P07AtanP1 : Rat := ((888127377239229300625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G039082P07AtanP2 : Rat := ((788770238201832311588482079527526625390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G039082P07AtanP3 : Rat := ((700528442898555479923764294197127271796553206668890586181640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G039082P07AtanP4 : Rat := ((622158488672975284936210617856474325253964380195784414722492714714770800933837890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G039082P07AtanP5 : Rat := ((552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G039082P07AtanP6 : Rat := ((490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G039082P07AtanH6_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 6 0 = q11EdgeS000G039082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P07AtanH5_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 5 1 = q11EdgeS000G039082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-888127377239229300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH6)) = q11EdgeS000G039082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P07AtanDown ^ 2) 5 0 q11EdgeS000G039082P07AtanH6 q11EdgeS000G039082P07AtanH5 q11EdgeS000G039082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ecc0a9d913c5250f : q11EdgeS000G039082P07AtanH4 = N3.frac (3316552857545077166736359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanH4_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 4 2 = q11EdgeS000G039082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH4 = N3.frac (3316552857545077166736359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecc0a9d913c5250f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-888127377239229300625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-888127377239229300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH5) = N3.frac (-888127377239229300625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-888127377239229300625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316552857545077166736359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH5)) = N3.frac (3316552857545077166736359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316552857545077166736359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316552857545077166736359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH5)) = q11EdgeS000G039082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P07AtanDown ^ 2) 4 1 q11EdgeS000G039082P07AtanH5 q11EdgeS000G039082P07AtanH4 q11EdgeS000G039082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_968c8b452fdecc20 : q11EdgeS000G039082P07AtanH3 = N3.frac (9022422731249034341737632344792528813379780139039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanH3_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 3 3 = q11EdgeS000G039082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH3 = N3.frac (9022422731249034341737632344792528813379780139039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_968c8b452fdecc20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P07AtanH4 = N3.frac (3316552857545077166736359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecc0a9d913c5250f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-888127377239229300625 : Int) * (3316552857545077166736359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2945521390846780663952508234210338677328924375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH4) = N3.frac (-2945521390846780663952508234210338677328924375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2945521390846780663952508234210338677328924375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9022422731249034341737632344792528813379780139039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH4)) = N3.frac (9022422731249034341737632344792528813379780139039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9022422731249034341737632344792528813379780139039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9022422731249034341737632344792528813379780139039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH4)) = q11EdgeS000G039082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P07AtanDown ^ 2) 3 2 q11EdgeS000G039082P07AtanH4 q11EdgeS000G039082P07AtanH3 q11EdgeS000G039082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_376d71b57a44b10f : q11EdgeS000G039082P07AtanH2 = N3.frac (19091575570120203775350892380957657307907914060013954489331109322223651637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanH2_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 2 4 = q11EdgeS000G039082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH2 = N3.frac (19091575570120203775350892380957657307907914060013954489331109322223651637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_376d71b57a44b10f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P07AtanH3 = N3.frac (9022422731249034341737632344792528813379780139039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_968c8b452fdecc20
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-888127377239229300625 : Int) * (9022422731249034341737632344792528813379780139039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8013060636647808683650173854851449257312002168471408315881565229599375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH3) = N3.frac (-8013060636647808683650173854851449257312002168471408315881565229599375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8013060636647808683650173854851449257312002168471408315881565229599375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19091575570120203775350892380957657307907914060013954489331109322223651637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH3)) = N3.frac (19091575570120203775350892380957657307907914060013954489331109322223651637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19091575570120203775350892380957657307907914060013954489331109322223651637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19091575570120203775350892380957657307907914060013954489331109322223651637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH3)) = q11EdgeS000G039082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P07AtanDown ^ 2) 2 3 q11EdgeS000G039082P07AtanH3 q11EdgeS000G039082P07AtanH2 q11EdgeS000G039082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e73fcf03328e950 : q11EdgeS000G039082P07AtanH1 = N3.frac (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanH1_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 1 5 = q11EdgeS000G039082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH1 = N3.frac (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e73fcf03328e950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P07AtanH2 = N3.frac (19091575570120203775350892380957657307907914060013954489331109322223651637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_376d71b57a44b10f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-888127377239229300625 : Int) * (19091575570120203775350892380957657307907914060013954489331109322223651637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-3391150187691080085035415460253777506240655699434168909297351043413999968588309619990629274625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH2) = N3.frac (-3391150187691080085035415460253777506240655699434168909297351043413999968588309619990629274625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-3391150187691080085035415460253777506240655699434168909297351043413999968588309619990629274625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH2)) = N3.frac (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH2)) = q11EdgeS000G039082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P07AtanDown ^ 2) 1 4 q11EdgeS000G039082P07AtanH2 q11EdgeS000G039082P07AtanH1 q11EdgeS000G039082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd4c755d1dab3c16 : q11EdgeS000G039082P07AtanH0 = N3.frac (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanH0_exact : hsum (-q11EdgeS000G039082P07AtanDown ^ 2) 0 6 = q11EdgeS000G039082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge8 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (-888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P07AtanH0 = N3.frac (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd4c755d1dab3c16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P07AtanH1 = N3.frac (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e73fcf03328e950
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-888127377239229300625 : Int) * (1924003401756567627076097452216178013404793503145826728972603474764917080716286561689791566359551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1708760095001415587360553179559067623158290715632874966079048094663598852572508814719777179707764223149945663019019375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH1) = N3.frac (-1708760095001415587360553179559067623158290715632874966079048094663598852572508814719777179707764223149945663019019375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1708760095001415587360553179559067623158290715632874966079048094663598852572508814719777179707764223149945663019019375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH1)) = N3.frac (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P07AtanDown ^ 2)) * q11EdgeS000G039082P07AtanH1)) = q11EdgeS000G039082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P07AtanDown ^ 2) 0 5 q11EdgeS000G039082P07AtanH1 q11EdgeS000G039082P07AtanH0 q11EdgeS000G039082P07AtanH1_exact hBridge33
theorem q11EdgeS000G039082P07AtanP0_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1b176839d3f508a : q11EdgeS000G039082P07AtanP1 = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanP1_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP1 = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e1b176839d3f508a
  have hBridge2 : q11EdgeS000G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge10 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (888127377239229300625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07AtanP0 * (q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (888127377239229300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (888127377239229300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P07AtanP0 * (q11EdgeS000G039082P07AtanDown ^ 2)) = q11EdgeS000G039082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07AtanDown ^ 2) 0 q11EdgeS000G039082P07AtanP0 q11EdgeS000G039082P07AtanP1 q11EdgeS000G039082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_217bc33746f19eb6 : q11EdgeS000G039082P07AtanP2 = N3.frac (788770238201832311588482079527526625390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanP2_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP2 = N3.frac (788770238201832311588482079527526625390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_217bc33746f19eb6
  have hBridge2 : q11EdgeS000G039082P07AtanP1 = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e1b176839d3f508a
  have hBridge3 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge10 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (888127377239229300625 : Int) * (888127377239229300625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (788770238201832311588482079527526625390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07AtanP1 * (q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (788770238201832311588482079527526625390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788770238201832311588482079527526625390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (788770238201832311588482079527526625390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P07AtanP1 * (q11EdgeS000G039082P07AtanDown ^ 2)) = q11EdgeS000G039082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07AtanDown ^ 2) 1 q11EdgeS000G039082P07AtanP1 q11EdgeS000G039082P07AtanP2 q11EdgeS000G039082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd6e54b7b26c1c92 : q11EdgeS000G039082P07AtanP3 = N3.frac (700528442898555479923764294197127271796553206668890586181640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanP3_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP3 = N3.frac (700528442898555479923764294197127271796553206668890586181640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd6e54b7b26c1c92
  have hBridge2 : q11EdgeS000G039082P07AtanP2 = N3.frac (788770238201832311588482079527526625390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_217bc33746f19eb6
  have hBridge3 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge10 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788770238201832311588482079527526625390625 : Int) * (888127377239229300625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (700528442898555479923764294197127271796553206668890586181640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07AtanP2 * (q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (700528442898555479923764294197127271796553206668890586181640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (700528442898555479923764294197127271796553206668890586181640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (700528442898555479923764294197127271796553206668890586181640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P07AtanP2 * (q11EdgeS000G039082P07AtanDown ^ 2)) = q11EdgeS000G039082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07AtanDown ^ 2) 2 q11EdgeS000G039082P07AtanP2 q11EdgeS000G039082P07AtanP3 q11EdgeS000G039082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7180bb1b8819ab26 : q11EdgeS000G039082P07AtanP4 = N3.frac (622158488672975284936210617856474325253964380195784414722492714714770800933837890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanP4_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP4 = N3.frac (622158488672975284936210617856474325253964380195784414722492714714770800933837890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7180bb1b8819ab26
  have hBridge2 : q11EdgeS000G039082P07AtanP3 = N3.frac (700528442898555479923764294197127271796553206668890586181640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd6e54b7b26c1c92
  have hBridge3 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge10 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (700528442898555479923764294197127271796553206668890586181640625 : Int) * (888127377239229300625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (622158488672975284936210617856474325253964380195784414722492714714770800933837890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07AtanP3 * (q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (622158488672975284936210617856474325253964380195784414722492714714770800933837890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (622158488672975284936210617856474325253964380195784414722492714714770800933837890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (622158488672975284936210617856474325253964380195784414722492714714770800933837890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P07AtanP3 * (q11EdgeS000G039082P07AtanDown ^ 2)) = q11EdgeS000G039082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07AtanDown ^ 2) 3 q11EdgeS000G039082P07AtanP3 q11EdgeS000G039082P07AtanP4 q11EdgeS000G039082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38228721b31f612c : q11EdgeS000G039082P07AtanP5 = N3.frac (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanP5_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP5 = N3.frac (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38228721b31f612c
  have hBridge2 : q11EdgeS000G039082P07AtanP4 = N3.frac (622158488672975284936210617856474325253964380195784414722492714714770800933837890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7180bb1b8819ab26
  have hBridge3 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge10 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (622158488672975284936210617856474325253964380195784414722492714714770800933837890625 : Int) * (888127377239229300625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07AtanP4 * (q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P07AtanP4 * (q11EdgeS000G039082P07AtanDown ^ 2)) = q11EdgeS000G039082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07AtanDown ^ 2) 4 q11EdgeS000G039082P07AtanP4 q11EdgeS000G039082P07AtanP5 q11EdgeS000G039082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05d95b2a6f6d2c13 : q11EdgeS000G039082P07AtanP6 = N3.frac (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanP6_exact : (q11EdgeS000G039082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P07AtanP6 = N3.frac (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_05d95b2a6f6d2c13
  have hBridge2 : q11EdgeS000G039082P07AtanP5 = N3.frac (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38228721b31f612c
  have hBridge3 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29801466025 : Int) * (29801466025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (888127377239229300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P07AtanDown ^ 2) = (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanDown) := pow_two q11EdgeS000G039082P07AtanDown
  have hBridge10 : (q11EdgeS000G039082P07AtanDown ^ 2) = N3.frac (888127377239229300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (552555986772252290719367210109619668803151733293487432887866743728575580187430861408567276096343994140625 : Int) * (888127377239229300625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P07AtanP5 * (q11EdgeS000G039082P07AtanDown ^ 2)) = N3.frac (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P07AtanP5 * (q11EdgeS000G039082P07AtanDown ^ 2)) = q11EdgeS000G039082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P07AtanDown ^ 2) 5 q11EdgeS000G039082P07AtanP5 q11EdgeS000G039082P07AtanP6 q11EdgeS000G039082P07AtanP5_exact hBridge19
def q11EdgeS000G039082P07AtanSeries : QI := ⟨((204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Rat) / (9009 * 2 ^ 507)), ((204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G039082P07AtanShifted : QI := ⟨((204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Rat) / (9009 * 2 ^ 507)), ((204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G039082P07AtanPositive : QI := ⟨((545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G039082P07AtanValue : QI := ⟨((1667564173809 : Rat) / 1099511627776), ((1667564173811 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c3f7e983be5c14d2 : q11EdgeS000G039082P07AtanSeries.lo = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec8ab5bd261e77d5 : q11EdgeS000G039082P07AtanSeries.hi = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanSeries_exact : atser q11EdgeS000G039082P07AtanRatio = q11EdgeS000G039082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P07AtanRatio q11EdgeS000G039082P07AtanDown q11EdgeS000G039082P07AtanUp q11EdgeS000G039082P07AtanH0 q11EdgeS000G039082P07AtanP6 q11EdgeS000G039082P07AtanSeries
    q11EdgeS000G039082P07AtanDown_exact q11EdgeS000G039082P07AtanUp_exact q11EdgeS000G039082P07AtanH0_exact q11EdgeS000G039082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07AtanDown = N3.frac (29801466025) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P07AtanUp = N3.frac (59602932051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P07AtanH0 = N3.frac (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd4c755d1dab3c16
  have hBridge7 : q11EdgeS000G039082P07AtanP6 = N3.frac (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_05d95b2a6f6d2c13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29801466025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29801466025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (29801466025 : Int) * (1745849018727486526435639433342010491859738305408050615650763660970442653156871776222725759756948014277905618963068883857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (52028860216386778451216972921892177878351530174009094183796566507715265257265373234382964562288998505194219211684493071999056458425 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanH0) = N3.frac (52028860216386778451216972921892177878351530174009094183796566507715265257265373234382964562288998505194219211684493071999056458425) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29801466025 : Int) * (490740099309874705610515710079312794738833621175470684904722152670182015128499380187334071637793642649606304228305816650390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) = N3.frac (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) / (13 : Rat)) = N3.frac (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((52028860216386778451216972921892177878351530174009094183796566507715265257265373234382964562288998505194219211684493071999056458425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanH0) - ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) / (13 : Rat))) = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((52028860216386778451216972921892177878351530174009094183796566507715265257265373234382964562288998505194219211684493071999056458425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (14624774396688356986258660816657390307757148909588510179571557594865292354418010287886394471238623347383233255085669638216495513916015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (204421855562308676155700603860523015353232362245200055802593678598919842111182143467081000165835754493864279536297111529930036219428813986182809693536709725 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanH0) + ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) / (13 : Rat))) = N3.frac (204421855562308676155700603860523015353232362245200055802593678598919842111182143467081000165835754493864279536297111529930036219428813986182809693536709725) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59602932051 : Int) * 549755813888 - (29801466025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G039082P07AtanUp - q11EdgeS000G039082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((204421855562308676155700603860523015353232362245200055802593678598919842111182143467081000165835754493864279536297111529930036219428813986182809693536709725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanH0) + ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P07AtanUp - q11EdgeS000G039082P07AtanDown)) = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P07AtanSeries.lo = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3f7e983be5c14d2
  have hBridge52 : q11EdgeS000G039082P07AtanSeries.hi = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec8ab5bd261e77d5
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanH0) - ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) / (13 : Rat))) = q11EdgeS000G039082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanH0) + ((q11EdgeS000G039082P07AtanDown * q11EdgeS000G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P07AtanUp - q11EdgeS000G039082P07AtanDown)) = q11EdgeS000G039082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cfb8d35a11881b5f : q11EdgeS000G039082P07AtanShifted.lo = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3791bb9df2c4665e : q11EdgeS000G039082P07AtanShifted.hi = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanShifted_exact : atanS q11EdgeS000G039082P07AtanReduced = q11EdgeS000G039082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P07AtanReduced q11EdgeS000G039082P07AtanRatio q11EdgeS000G039082P07AtanIndex q11EdgeS000G039082P07AtanSeries q11EdgeS000G039082P07AtanShifted
    q11EdgeS000G039082P07AtanIndex_exact q11EdgeS000G039082P07AtanRatio_exact q11EdgeS000G039082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07AtanSeries.lo = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3f7e983be5c14d2
  have hBridge5 : q11EdgeS000G039082P07AtanSeries.hi = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec8ab5bd261e77d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P07AtanSeries.lo) = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P07AtanSeries.hi) = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P07AtanShifted.lo = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfb8d35a11881b5f
  have hBridge17 : q11EdgeS000G039082P07AtanShifted.hi = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3791bb9df2c4665e
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P07AtanSeries.lo) = q11EdgeS000G039082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P07AtanSeries.hi) = q11EdgeS000G039082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e687502a16b0b2b7 : q11EdgeS000G039082P07AtanPositive.lo = N3.frac (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9f724e7d5acd3c0 : q11EdgeS000G039082P07AtanPositive.hi = N3.frac (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P07AtanPositive_exact : atanP q11EdgeS000G039082P07AtanMagnitude = q11EdgeS000G039082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P07AtanMagnitude q11EdgeS000G039082P07AtanReduced q11EdgeS000G039082P07AtanShifted q11EdgeS000G039082P07AtanPositive
    q11EdgeS000G039082P07AtanReduced_exact q11EdgeS000G039082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07AtanMagnitude = N3.frac (800143021774627094147) (43374593731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43374593731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43374593731249999999 rfl
  have hInt7 : (1 : Int) * 43374593731250000000 < (800143021774627094147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756768428043377094146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P07AtanShifted.lo = N3.frac (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfb8d35a11881b5f
  have hBridge24 : q11EdgeS000G039082P07AtanShifted.hi = N3.frac (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3791bb9df2c4665e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (204421855565741761200841811625722821193467547212056637915297380393120299270516246737958352274193156554716208145693947567829542111233634642053745748507946077 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P07AtanShifted.hi) = N3.frac (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (204421855562308655885763290050460232398728470358057089251185289909244733225003316983785796942473495483321542399565152056768744670690695418120027405939053475 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P07AtanShifted.lo) = N3.frac (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P07AtanPositive.lo = N3.frac (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e687502a16b0b2b7
  have hBridge46 : q11EdgeS000G039082P07AtanPositive.hi = N3.frac (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9f724e7d5acd3c0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P07AtanShifted.hi) = q11EdgeS000G039082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P07AtanShifted.lo) = q11EdgeS000G039082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P07AtanValue_exact : atanI q11EdgeS000G039082P07AtanArgument = q11EdgeS000G039082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P07AtanArgument q11EdgeS000G039082P07AtanMagnitude q11EdgeS000G039082P07AtanPositive q11EdgeS000G039082P07AtanValue
    q11EdgeS000G039082P07AtanMagnitude_exact q11EdgeS000G039082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07AtanArgument = N3.frac (800143021774627094147) (43374593731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43374593731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43374593731249999999 rfl
  have hInt7 : (0 : Int) * 43374593731250000000 ≤ (800143021774627094147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800143021774627094147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P07AtanPositive.lo = N3.frac (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e687502a16b0b2b7
  have hBridge10 : q11EdgeS000G039082P07AtanPositive.hi = N3.frac (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9f724e7d5acd3c0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1667564173809 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336997243306237685013667042764925655077392769842267249704613833845367341029718348823027380418028288210883351869457553751832677694598314288257418472418385742201263275114496 rfl
  have hInt13 : (545968020145430131232475105009824674966856694522334724512479295276171654911114442475304104837129402678096109324432033977621949867864397218910676944543598139165128655569971 : Int) * 1099511627776 < ((1667564173809 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22987815123161022346548118108119276103267974698772431550940022785224326106630687614269741917958901141806322658193675248680484710453950189494494431056814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P07AtanPositive.lo) = N3.frac (1667564173809) 1099511627776 := root129_rdn_cert (1667564173809 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1667564173811 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 336999370742255349427439526207815166588251787123398471378803761252263338606175323592401258796222875486477876267709797471222052858904137964719730283857727210190240871350271 rfl
  have hInt17 : (545968020145757537670725847560354712631574018348207169309231911827310420941056393444302681929269398008235119669286179091013358201491932083236755629509771002729730505243597 : Int) * 1099511627776 ≤ (1667564173811 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22985687687143357932775634665229764592408957417641209876750095378328328530173712844895863539764313866211798259941431529291109546148126513032182619617472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G039082P07AtanPositive.hi) = N3.frac (1667564173811) 1099511627776 := root129_rup_cert (1667564173811 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P07AtanValue.lo = N3.frac (1667564173809) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082P07AtanValue.hi = N3.frac (1667564173811) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667564173809 : Int) * 1099511627776 = (1667564173809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P07AtanPositive.lo) = q11EdgeS000G039082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667564173811 : Int) * 1099511627776 = (1667564173811 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P07AtanPositive.hi) = q11EdgeS000G039082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P07 : EV := ⟨⟨((-235630400913 : Rat) / 274877906944), ((-942521603649 : Rat) / 1099511627776)⟩, ⟨((544451709837 : Rat) / 2199023255552), ((34028231865 : Rat) / 137438953472)⟩, ⟨((1667564173809 : Rat) / 1099511627776), ((1667564173811 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082P07AtU_exact : edge q11EdgeS000G039082P07U q11EdgeS000G039082Y = q11EdgeS000G039082P07 := by
  refine q11Edge082_exact q11EdgeS000G039082P07U q11EdgeS000G039082Y q11EdgeS000G039082P07LogArgument q11EdgeS000G039082P07AtanArgument q11EdgeS000G039082P07LogValue q11EdgeS000G039082P07AtanValue q11EdgeS000G039082P07
    q11EdgeS000G039082P07LogArgument_exact q11EdgeS000G039082P07AtanArgument_exact q11EdgeS000G039082P07LogValue_exact q11EdgeS000G039082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P07U = N3.frac (800143021774627094147) (625574010528052780625) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (625574010528052780625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625574010528052780624 rfl
  have hInt18 : (0 : Int) * 625574010528052780625 ≤ (800143021774627094147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800143021774627094147 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P07LogValue.lo = N3.frac (544451709837) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G039082P07LogValue.hi = N3.frac (34028231865) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544451709837 : Int) * (2199023255552 : Int) = (544451709837 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) = N3.frac (544451709837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (34028231865 : Int) * (137438953472 : Int) = (34028231865 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) = N3.frac (34028231865) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P07AtanValue.lo = N3.frac (1667564173809) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082P07AtanValue.hi = N3.frac (1667564173811) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544451709837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654571545715 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654571545715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275130359444023949654654713856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800143021774627094147 : Int) * (-1654571545715 : Int) * (275130359444023949654654713856000 : Int) = (-264778775266143130706104123886021 : Int) * 625574010528052780625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) - (1 : Rat))) = N3.frac (-264778775266143130706104123886021) (275130359444023949654654713856000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1667564173809 : Int) * (8597823732625748426707959808 : Int) = (904123981996911710435390625 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.lo) = N3.frac (904123981996911710435390625) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275130359444023949654654713856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275130359444023949654654713856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-264778775266143130706104123886021 : Int) * 8597823732625748426707959808 + (904123981996911710435390625 : Int) * 275130359444023949654654713856000) * (275130359444023949654654713856000 : Int) = (-235846807842241955972171623886021 : Int) * 275130359444023949654654713856000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.lo)) = N3.frac (-235846807842241955972171623886021) (275130359444023949654654713856000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((34028231865 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103410721607 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) - (1 : Rat)) = N3.frac (-103410721607) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625574010528052780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85978237326257484267079598080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800143021774627094147 : Int) * (-103410721607 : Int) * (85978237326257484267079598080000 : Int) = (-82743367270519701529074796134229 : Int) * 625574010528052780625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82743367270519701529074796134229) (85978237326257484267079598080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1667564173811 : Int) * (8597823732625748426707959808 : Int) = (904123981997996075278671875 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.hi) = N3.frac (904123981997996075278671875) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85978237326257484267079598080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85978237326257484267079598080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82743367270519701529074796134229 : Int) * 8597823732625748426707959808 + (904123981997996075278671875 : Int) * 85978237326257484267079598080000) * (85978237326257484267079598080000 : Int) = (-73702127450539740776288077384229 : Int) * 85978237326257484267079598080000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.hi)) = N3.frac (-73702127450539740776288077384229) (85978237326257484267079598080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275130359444023949654654713856000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-942521603652 : Int) * 275130359444023949654654713856000 ≤ (-235846807842241955972171623886021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135700932195525753342112200392704 rfl
  have hInt80 : (-235846807842241955972171623886021 : Int) * 1099511627776 < ((-942521603652 : Int)+1) * 275130359444023949654654713856000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139429427248498196312542513463295 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.lo))) = N3.frac (-942521603652) 1099511627776 := root129_rdn_cert (-942521603652 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85978237326257484267079598080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-942521603649 : Int)-1) * 85978237326257484267079598080000 < (-73702127450539740776288077384229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47329013508921856723981011255295 rfl
  have hInt84 : (-73702127450539740776288077384229 : Int) * 1099511627776 ≤ (-942521603649 : Int) * 85978237326257484267079598080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38649223817335627543098586824704 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.hi))) = N3.frac (-942521603649) 1099511627776 := root129_rup_cert (-942521603649 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P07.g.lo = N3.frac (-235630400913) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-942521603652 : Int) * 274877906944 = (-235630400913 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.lo))) = q11EdgeS000G039082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P07.g.hi = N3.frac (-942521603649) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-942521603649 : Int) * 1099511627776 = (-942521603649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P07AtanValue.hi))) = q11EdgeS000G039082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P07.l.lo = N3.frac (544451709837) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544451709837 : Int) * 2199023255552 = (544451709837 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.lo) = q11EdgeS000G039082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P07.l.hi = N3.frac (34028231865) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (34028231865 : Int) * 137438953472 = (34028231865 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P07LogValue.hi) = q11EdgeS000G039082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P07.a.lo = N3.frac (1667564173809) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1667564173809 : Int) * 1099511627776 = (1667564173809 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082P07AtanValue.lo = q11EdgeS000G039082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P07.a.hi = N3.frac (1667564173811) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1667564173811 : Int) * 1099511627776 = (1667564173811 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082P07AtanValue.hi = q11EdgeS000G039082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P07_exact : edge (q11EdgeS000G039082X - pinnedEdge 7) q11EdgeS000G039082Y = q11EdgeS000G039082P07 := by
  rw [q11EdgeS000G039082P07U_exact]
  exact q11EdgeS000G039082P07AtU_exact

end Li2Lean.P0.Q11Data
end
