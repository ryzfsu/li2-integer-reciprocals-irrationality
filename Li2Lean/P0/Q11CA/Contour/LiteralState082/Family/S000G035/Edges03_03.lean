/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082P03U : Rat := ((22260312546829205751 : Rat) / 12509271740416401250)
def q11EdgeS000G035082P03LogArgument : Rat := ((496129288856492382920151386269491474001 : Rat) / 156481879475580380378424740001001562500)
def q11EdgeS000G035082P03AtanArgument : Rat := ((22260312546829205751 : Rat) / 779598726250000000)
theorem q11EdgeS000G035082P03U_exact : q11EdgeS000G035082X - pinnedEdge 3 = q11EdgeS000G035082P03U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (20 : Int) * 50037086961665605000) * (12509271740416401250 : Int) = (22260312546829205751 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 3) = N3.frac (22260312546829205751) (12509271740416401250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P03U = N3.frac (22260312546829205751) (12509271740416401250) := rfl
  have hInt9 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22260312546829205751 : Int) * 12509271740416401250 = (22260312546829205751 : Int) * 12509271740416401250 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 3) = q11EdgeS000G035082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P03LogArgument_exact : q11EdgeS000G035082P03U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P03LogArgument := by
  have hBridge1 : q11EdgeS000G035082P03U = N3.frac (22260312546829205751) (12509271740416401250) := rfl
  have hInt2 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22260312546829205751 : Int) * (22260312546829205751 : Int) * (156481879475580380378424740001001562500 : Int) = (495521514682521760481088886269491474001 : Int) * 12509271740416401250 * 12509271740416401250 := rfl
  have hBridge6 : (q11EdgeS000G035082P03U * q11EdgeS000G035082P03U) = N3.frac (495521514682521760481088886269491474001) (156481879475580380378424740001001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03U ^ 2) = (q11EdgeS000G035082P03U * q11EdgeS000G035082P03U) := pow_two q11EdgeS000G035082P03U
  have hBridge8 : (q11EdgeS000G035082P03U ^ 2) = N3.frac (495521514682521760481088886269491474001) (156481879475580380378424740001001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((495521514682521760481088886269491474001 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 156481879475580380378424740001001562500) * (156481879475580380378424740001001562500 : Int) = (496129288856492382920151386269491474001 : Int) * 156481879475580380378424740001001562500 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P03U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (496129288856492382920151386269491474001) (156481879475580380378424740001001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P03LogArgument = N3.frac (496129288856492382920151386269491474001) (156481879475580380378424740001001562500) := rfl
  have hInt23 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496129288856492382920151386269491474001 : Int) * 156481879475580380378424740001001562500 = (496129288856492382920151386269491474001 : Int) * 156481879475580380378424740001001562500 := rfl
  have hBridge26 : ((q11EdgeS000G035082P03U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P03AtanArgument_exact : q11EdgeS000G035082P03U / q11EdgeS000G035082Y = q11EdgeS000G035082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P03U = N3.frac (22260312546829205751) (12509271740416401250) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (779598726250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22260312546829205751 : Int) * 10007417392333121 * (779598726250000000 : Int) = (22260312546829205751 : Int) * 12509271740416401250 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P03U / q11EdgeS000G035082Y) = N3.frac (22260312546829205751) (779598726250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P03AtanArgument = N3.frac (22260312546829205751) (779598726250000000) := rfl
  have hInt10 : (779598726250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (779598726250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22260312546829205751 : Int) * 779598726250000000 = (22260312546829205751 : Int) * 779598726250000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P03U / q11EdgeS000G035082Y) = q11EdgeS000G035082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P03LogK : Int := 2
def q11EdgeS000G035082P03LogDown : Rat := ((108938316813 : Rat) / 137438953472)
def q11EdgeS000G035082P03LogUp : Rat := ((871506534505 : Rat) / 1099511627776)
def q11EdgeS000G035082P03LogY : Rat := ((-28500636659 : Rat) / 246377270285)
theorem q11EdgeS000G035082P03LogK_exact : logRed q11EdgeS000G035082P03LogArgument = q11EdgeS000G035082P03LogK := by
  have hBridge1 : q11EdgeS000G035082P03LogArgument = N3.frac (496129288856492382920151386269491474001) (156481879475580380378424740001001562500) := rfl
  have hInt2 : (156481879475580380378424740001001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13959093476712582796190472565402973999 : Int) * 496129288856492382920151386269491474001 + (44257617194350414840416426911655451896 : Int) * 156481879475580380378424740001001562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P03LogArgument.num = (496129288856492382920151386269491474001 : Int) ∧ q11EdgeS000G035082P03LogArgument.den = (156481879475580380378424740001001562500 : Nat) := N3.canonical hInt2 (-13959093476712582796190472565402973999) (44257617194350414840416426911655451896) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 496129288856492382920151386269491474001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (496129288856492382920151386269491474001 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 496129288856492382920151386269491474001 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156481879475580380378424740001001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156481879475580380378424740001001562500 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156481879475580380378424740001001562500 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496129288856492382920151386269491474001 : Int) * 1 * (625927517902321521513698960004006250000 : Int) = (496129288856492382920151386269491474001 : Int) * 156481879475580380378424740001001562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P03LogArgument / pow2z (2 : Int)) = N3.frac (496129288856492382920151386269491474001) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (625927517902321521513698960004006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625927517902321521513698960004006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (496129288856492382920151386269491474001 : Int) * 3 ≤ (4 : Int) * 625927517902321521513698960004006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1015322205039808937294341681207550577997 rfl
  have hBridge42 : (q11EdgeS000G035082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (625927517902321521513698960004006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625927517902321521513698960004006249999 rfl
  have hInt45 : (2 : Int) * 625927517902321521513698960004006250000 ≤ (496129288856492382920151386269491474001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236532830764834105733056238800461922003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 496129288856492382920151386269491474001 : Int) - (Nat.log2 156481879475580380378424740001001562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G035082P03LogDown_exact : rdn (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK) = q11EdgeS000G035082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogArgument = N3.frac (496129288856492382920151386269491474001) (156481879475580380378424740001001562500) := rfl
  have hInt10 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (496129288856492382920151386269491474001 : Int) * 1 * (625927517902321521513698960004006250000 : Int) = (496129288856492382920151386269491474001 : Int) * 156481879475580380378424740001001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK) = N3.frac (496129288856492382920151386269491474001) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625927517902321521513698960004006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871506534504 : Int) * 625927517902321521513698960004006250000 ≤ (496129288856492382920151386269491474001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208588819500489954111117892736443451776 rfl
  have hInt18 : (496129288856492382920151386269491474001 : Int) * 1099511627776 < ((871506534504 : Int)+1) * 625927517902321521513698960004006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417338698401831567402581067267562798223 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK)) = N3.frac (871506534504) 1099511627776 := root129_rdn_cert (871506534504 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P03LogDown = N3.frac (108938316813) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871506534504 : Int) * 137438953472 = (108938316813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK)) = q11EdgeS000G035082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P03LogUp_exact : rup (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK) = q11EdgeS000G035082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogArgument = N3.frac (496129288856492382920151386269491474001) (156481879475580380378424740001001562500) := rfl
  have hInt10 : (156481879475580380378424740001001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (496129288856492382920151386269491474001 : Int) * 1 * (625927517902321521513698960004006250000 : Int) = (496129288856492382920151386269491474001 : Int) * 156481879475580380378424740001001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK) = N3.frac (496129288856492382920151386269491474001) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625927517902321521513698960004006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871506534505 : Int)-1) * 625927517902321521513698960004006250000 < (496129288856492382920151386269491474001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208588819500489954111117892736443451775 rfl
  have hInt18 : (496129288856492382920151386269491474001 : Int) * 1099511627776 ≤ (871506534505 : Int) * 625927517902321521513698960004006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417338698401831567402581067267562798224 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK)) = N3.frac (871506534505) 1099511627776 := root129_rup_cert (871506534505 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P03LogUp = N3.frac (871506534505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871506534505 : Int) * 1099511627776 = (871506534505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P03LogArgument / pow2z q11EdgeS000G035082P03LogK)) = q11EdgeS000G035082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P03LogY_exact : logCoordinate q11EdgeS000G035082P03LogDown = q11EdgeS000G035082P03LogY := by
  have hBridge1 : q11EdgeS000G035082P03LogDown = N3.frac (108938316813) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((108938316813 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-28500636659 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P03LogDown - (1 : Rat)) = N3.frac (-28500636659) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((108938316813 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (246377270285 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P03LogDown + (1 : Rat)) = N3.frac (246377270285) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28500636659 : Int) * 137438953472 * (246377270285 : Int) = (-28500636659 : Int) * 137438953472 * (246377270285 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P03LogDown - (1 : Rat)) / (q11EdgeS000G035082P03LogDown + (1 : Rat))) = N3.frac (-28500636659) (246377270285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P03LogDown = ((q11EdgeS000G035082P03LogDown - (1 : Rat)) / (q11EdgeS000G035082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P03LogDown = N3.frac (-28500636659) (246377270285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt23 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28500636659 : Int) * 246377270285 = (-28500636659 : Int) * 246377270285 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P03LogDown = q11EdgeS000G035082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P03LogH0 : Rat := ((52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508 : Rat) / 51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375)
def q11EdgeS000G035082P03LogH1 : Rat := ((287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093 : Rat) / 855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375)
def q11EdgeS000G035082P03LogH2 : Rat := ((2845437413347152357330205929280767857871113100318109887280243425812128 : Rat) / 14091083374918812087687525945237886548450250981031553989636438448234375)
def q11EdgeS000G035082P03LogH3 : Rat := ((33511261607592914732895093651058603170835167613 : Rat) / 232136325773355713266097201804263073298607539375)
def q11EdgeS000G035082P03LogH4 : Rat := ((61366357186698399630364 : Rat) / 546315833817791495831025)
def q11EdgeS000G035082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P03LogP1 : Rat := ((812286289968334682281 : Rat) / 60701759313087943981225)
def q11EdgeS000G035082P03LogP2 : Rat := ((659809016870521493097727147326245215362961 : Rat) / 3684703583704058940731701615940683703152500625)
def q11EdgeS000G035082P03LogP3 : Rat := ((535953818401410251840547297769761349980573518012918260030394041 : Rat) / 223667990078076382344246443575204548388099221921135777613276800765625)
def q11EdgeS000G035082P03LogP4 : Rat := ((435347938743644116293131951772729986450385241761020330587627436551758804094970687521 : Rat) / 13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625)
def q11EdgeS000G035082P03LogP5 : Rat := ((353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401 : Rat) / 824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625)
def q11EdgeS000G035082P03LogP6 : Rat := ((287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681 : Rat) / 50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625)
theorem q11EdgeS000G035082P03LogH6_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 6 0 = q11EdgeS000G035082P03LogH6 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P03LogH5_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 5 1 = q11EdgeS000G035082P03LogH5 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812286289968334682281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60701759313087943981225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH6)) = q11EdgeS000G035082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 5 0 q11EdgeS000G035082P03LogH6 q11EdgeS000G035082P03LogH5 q11EdgeS000G035082P03LogH6_exact hBridge32
theorem q11EdgeS000G035082P03LogH4_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 4 2 = q11EdgeS000G035082P03LogH4 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH4 = N3.frac (61366357186698399630364) (546315833817791495831025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812286289968334682281 : Int) * (1 : Int) * (60701759313087943981225 : Int) = (73844208178939516571 : Int) * 60701759313087943981225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH5) = N3.frac (73844208178939516571) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (546315833817791495831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60701759313087943981225 + (73844208178939516571 : Int) * 9) * (546315833817791495831025 : Int) = (61366357186698399630364 : Int) * 9 * 60701759313087943981225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH5)) = N3.frac (61366357186698399630364) (546315833817791495831025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (546315833817791495831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (546315833817791495831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61366357186698399630364 : Int) * 546315833817791495831025 = (61366357186698399630364 : Int) * 546315833817791495831025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH5)) = q11EdgeS000G035082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 4 1 q11EdgeS000G035082P03LogH5 q11EdgeS000G035082P03LogH4 q11EdgeS000G035082P03LogH5_exact hBridge32
theorem q11EdgeS000G035082P03LogH3_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 3 3 = q11EdgeS000G035082P03LogH3 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH3 = N3.frac (33511261607592914732895093651058603170835167613) (232136325773355713266097201804263073298607539375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P03LogH4 = N3.frac (61366357186698399630364) (546315833817791495831025) := rfl
  have hInt19 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546315833817791495831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33162332253336530466585314543466153328372505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812286289968334682281 : Int) * (61366357186698399630364 : Int) * (33162332253336530466585314543466153328372505625 : Int) = (49847050608054895187111301084635691780380284 : Int) * 60701759313087943981225 * 546315833817791495831025 := rfl
  have hBridge23 : ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH4) = N3.frac (49847050608054895187111301084635691780380284) (33162332253336530466585314543466153328372505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33162332253336530466585314543466153328372505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232136325773355713266097201804263073298607539375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33162332253336530466585314543466153328372505625 + (49847050608054895187111301084635691780380284 : Int) * 7) * (232136325773355713266097201804263073298607539375 : Int) = (33511261607592914732895093651058603170835167613 : Int) * 7 * 33162332253336530466585314543466153328372505625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH4)) = N3.frac (33511261607592914732895093651058603170835167613) (232136325773355713266097201804263073298607539375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232136325773355713266097201804263073298607539375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232136325773355713266097201804263073298607539375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33511261607592914732895093651058603170835167613 : Int) * 232136325773355713266097201804263073298607539375 = (33511261607592914732895093651058603170835167613 : Int) * 232136325773355713266097201804263073298607539375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH4)) = q11EdgeS000G035082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 3 2 q11EdgeS000G035082P03LogH4 q11EdgeS000G035082P03LogH3 q11EdgeS000G035082P03LogH4_exact hBridge32
theorem q11EdgeS000G035082P03LogH2_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 2 4 = q11EdgeS000G035082P03LogH2 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH2 = N3.frac (2845437413347152357330205929280767857871113100318109887280243425812128) (14091083374918812087687525945237886548450250981031553989636438448234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P03LogH3 = N3.frac (33511261607592914732895093651058603170835167613) (232136325773355713266097201804263073298607539375) := rfl
  have hInt19 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232136325773355713266097201804263073298607539375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812286289968334682281 : Int) * (33511261607592914732895093651058603170835167613 : Int) * (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) = (27220738363389939792700740233190548181062904111799089352955736165253 : Int) * 60701759313087943981225 * 232136325773355713266097201804263073298607539375 := rfl
  have hBridge23 : ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH3) = N3.frac (27220738363389939792700740233190548181062904111799089352955736165253) (14091083374918812087687525945237886548450250981031553989636438448234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14091083374918812087687525945237886548450250981031553989636438448234375 + (27220738363389939792700740233190548181062904111799089352955736165253 : Int) * 5) * (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) = (2845437413347152357330205929280767857871113100318109887280243425812128 : Int) * 5 * 14091083374918812087687525945237886548450250981031553989636438448234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH3)) = N3.frac (2845437413347152357330205929280767857871113100318109887280243425812128) (14091083374918812087687525945237886548450250981031553989636438448234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2845437413347152357330205929280767857871113100318109887280243425812128 : Int) * 14091083374918812087687525945237886548450250981031553989636438448234375 = (2845437413347152357330205929280767857871113100318109887280243425812128 : Int) * 14091083374918812087687525945237886548450250981031553989636438448234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH3)) = q11EdgeS000G035082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 2 3 q11EdgeS000G035082P03LogH3 q11EdgeS000G035082P03LogH2 q11EdgeS000G035082P03LogH3_exact hBridge32
theorem q11EdgeS000G035082P03LogH1_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 1 5 = q11EdgeS000G035082P03LogH1 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH1 = N3.frac (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093) (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P03LogH2 = N3.frac (2845437413347152357330205929280767857871113100318109887280243425812128) (14091083374918812087687525945237886548450250981031553989636438448234375) := rfl
  have hInt19 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14091083374918812087687525945237886548450250981031553989636438448234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812286289968334682281 : Int) * (2845437413347152357330205929280767857871113100318109887280243425812128 : Int) * (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) = (2311309799824853190657340168592716502275000599052023468877431053099539505255117961276503968 : Int) * 60701759313087943981225 * 14091083374918812087687525945237886548450250981031553989636438448234375 := rfl
  have hBridge23 : ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH2) = N3.frac (2311309799824853190657340168592716502275000599052023468877431053099539505255117961276503968) (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 + (2311309799824853190657340168592716502275000599052023468877431053099539505255117961276503968 : Int) * 3) * (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) = (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093 : Int) * 3 * 855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH2)) = N3.frac (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093) (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093 : Int) * 855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 = (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093 : Int) * 855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH2)) = q11EdgeS000G035082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 1 4 q11EdgeS000G035082P03LogH2 q11EdgeS000G035082P03LogH1 q11EdgeS000G035082P03LogH2_exact hBridge32
theorem q11EdgeS000G035082P03LogH0_exact : hsum (q11EdgeS000G035082P03LogY ^ 2) 0 6 = q11EdgeS000G035082P03LogH0 := by
  have hBridge1 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt2 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge6 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge8 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P03LogH0 = N3.frac (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508) (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P03LogH1 = N3.frac (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093) (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375) := rfl
  have hInt19 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812286289968334682281 : Int) * (287429160294817085935473013610730017378349050358317059356343551011252673455405706964409707093 : Int) * (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) = (233474766244590741280695790885842910699360499052764720676996050537699782192784982505793943725485810569612427119133 : Int) * 60701759313087943981225 * 855353551484976698234447020326411902628222149277795107662398359874459401850451767009399609375 := rfl
  have hBridge23 : ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH1) = N3.frac (233474766244590741280695790885842910699360499052764720676996050537699782192784982505793943725485810569612427119133) (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 + (233474766244590741280695790885842910699360499052764720676996050537699782192784982505793943725485810569612427119133 : Int) * 1) * (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) = (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508 : Int) * 1 * 51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH1)) = N3.frac (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508) (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508 : Int) * 51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 = (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508 : Int) * 51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P03LogY ^ 2) * q11EdgeS000G035082P03LogH1)) = q11EdgeS000G035082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 0 5 q11EdgeS000G035082P03LogH1 q11EdgeS000G035082P03LogH0 q11EdgeS000G035082P03LogH1_exact hBridge32
theorem q11EdgeS000G035082P03LogP0_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P03LogP0 := by
  have hBridge1 : q11EdgeS000G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P03LogP1_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P03LogP1 := by
  have hBridge1 : q11EdgeS000G035082P03LogP1 = N3.frac (812286289968334682281) (60701759313087943981225) := rfl
  have hBridge2 : q11EdgeS000G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt4 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge8 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge10 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (812286289968334682281 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 1 * 60701759313087943981225 := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogP0 * (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812286289968334682281 : Int) * 60701759313087943981225 = (812286289968334682281 : Int) * 60701759313087943981225 := rfl
  have hBridge19 : (q11EdgeS000G035082P03LogP0 * (q11EdgeS000G035082P03LogY ^ 2)) = q11EdgeS000G035082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 0 q11EdgeS000G035082P03LogP0 q11EdgeS000G035082P03LogP1 q11EdgeS000G035082P03LogP0_exact hBridge19
theorem q11EdgeS000G035082P03LogP2_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P03LogP2 := by
  have hBridge1 : q11EdgeS000G035082P03LogP2 = N3.frac (659809016870521493097727147326245215362961) (3684703583704058940731701615940683703152500625) := rfl
  have hBridge2 : q11EdgeS000G035082P03LogP1 = N3.frac (812286289968334682281) (60701759313087943981225) := rfl
  have hBridge3 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt4 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge8 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge10 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge9.trans hBridge8
  have hInt11 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3684703583704058940731701615940683703152500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812286289968334682281 : Int) * (812286289968334682281 : Int) * (3684703583704058940731701615940683703152500625 : Int) = (659809016870521493097727147326245215362961 : Int) * 60701759313087943981225 * 60701759313087943981225 := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogP1 * (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (659809016870521493097727147326245215362961) (3684703583704058940731701615940683703152500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3684703583704058940731701615940683703152500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3684703583704058940731701615940683703152500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (659809016870521493097727147326245215362961 : Int) * 3684703583704058940731701615940683703152500625 = (659809016870521493097727147326245215362961 : Int) * 3684703583704058940731701615940683703152500625 := rfl
  have hBridge19 : (q11EdgeS000G035082P03LogP1 * (q11EdgeS000G035082P03LogY ^ 2)) = q11EdgeS000G035082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 1 q11EdgeS000G035082P03LogP1 q11EdgeS000G035082P03LogP2 q11EdgeS000G035082P03LogP1_exact hBridge19
theorem q11EdgeS000G035082P03LogP3_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P03LogP3 := by
  have hBridge1 : q11EdgeS000G035082P03LogP3 = N3.frac (535953818401410251840547297769761349980573518012918260030394041) (223667990078076382344246443575204548388099221921135777613276800765625) := rfl
  have hBridge2 : q11EdgeS000G035082P03LogP2 = N3.frac (659809016870521493097727147326245215362961) (3684703583704058940731701615940683703152500625) := rfl
  have hBridge3 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt4 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge8 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge10 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge9.trans hBridge8
  have hInt11 : (3684703583704058940731701615940683703152500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223667990078076382344246443575204548388099221921135777613276800765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659809016870521493097727147326245215362961 : Int) * (812286289968334682281 : Int) * (223667990078076382344246443575204548388099221921135777613276800765625 : Int) = (535953818401410251840547297769761349980573518012918260030394041 : Int) * 3684703583704058940731701615940683703152500625 * 60701759313087943981225 := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogP2 * (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (535953818401410251840547297769761349980573518012918260030394041) (223667990078076382344246443575204548388099221921135777613276800765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223667990078076382344246443575204548388099221921135777613276800765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223667990078076382344246443575204548388099221921135777613276800765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535953818401410251840547297769761349980573518012918260030394041 : Int) * 223667990078076382344246443575204548388099221921135777613276800765625 = (535953818401410251840547297769761349980573518012918260030394041 : Int) * 223667990078076382344246443575204548388099221921135777613276800765625 := rfl
  have hBridge19 : (q11EdgeS000G035082P03LogP2 * (q11EdgeS000G035082P03LogY ^ 2)) = q11EdgeS000G035082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 2 q11EdgeS000G035082P03LogP2 q11EdgeS000G035082P03LogP3 q11EdgeS000G035082P03LogP2_exact hBridge19
theorem q11EdgeS000G035082P03LogP4_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P03LogP4 := by
  have hBridge1 : q11EdgeS000G035082P03LogP4 = N3.frac (435347938743644116293131951772729986450385241761020330587627436551758804094970687521) (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625) := rfl
  have hBridge2 : q11EdgeS000G035082P03LogP3 = N3.frac (535953818401410251840547297769761349980573518012918260030394041) (223667990078076382344246443575204548388099221921135777613276800765625) := rfl
  have hBridge3 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt4 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge8 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge10 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge9.trans hBridge8
  have hInt11 : (223667990078076382344246443575204548388099221921135777613276800765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (535953818401410251840547297769761349980573518012918260030394041 : Int) * (812286289968334682281 : Int) * (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 : Int) = (435347938743644116293131951772729986450385241761020330587627436551758804094970687521 : Int) * 223667990078076382344246443575204548388099221921135777613276800765625 * 60701759313087943981225 := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogP3 * (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (435347938743644116293131951772729986450385241761020330587627436551758804094970687521) (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435347938743644116293131951772729986450385241761020330587627436551758804094970687521 : Int) * 13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 = (435347938743644116293131951772729986450385241761020330587627436551758804094970687521 : Int) * 13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 := rfl
  have hBridge19 : (q11EdgeS000G035082P03LogP3 * (q11EdgeS000G035082P03LogY ^ 2)) = q11EdgeS000G035082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 3 q11EdgeS000G035082P03LogP3 q11EdgeS000G035082P03LogP4 q11EdgeS000G035082P03LogP3_exact hBridge19
theorem q11EdgeS000G035082P03LogP5_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P03LogP5 := by
  have hBridge1 : q11EdgeS000G035082P03LogP5 = N3.frac (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401) (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625) := rfl
  have hBridge2 : q11EdgeS000G035082P03LogP4 = N3.frac (435347938743644116293131951772729986450385241761020330587627436551758804094970687521) (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625) := rfl
  have hBridge3 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt4 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge8 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge10 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge9.trans hBridge8
  have hInt11 : (13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435347938743644116293131951772729986450385241761020330587627436551758804094970687521 : Int) * (812286289968334682281 : Int) * (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 : Int) = (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401 : Int) * 13577040499761534892610270163911300041717811893298335042260291426578720664292885190625390625 * 60701759313087943981225 := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogP4 * (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401) (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401 : Int) * 824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 = (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401 : Int) * 824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 := rfl
  have hBridge19 : (q11EdgeS000G035082P03LogP4 * (q11EdgeS000G035082P03LogY ^ 2)) = q11EdgeS000G035082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 4 q11EdgeS000G035082P03LogP4 q11EdgeS000G035082P03LogP5 q11EdgeS000G035082P03LogP4_exact hBridge19
theorem q11EdgeS000G035082P03LogP6_exact : (q11EdgeS000G035082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P03LogP6 := by
  have hBridge1 : q11EdgeS000G035082P03LogP6 = N3.frac (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681) (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625) := rfl
  have hBridge2 : q11EdgeS000G035082P03LogP5 = N3.frac (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401) (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625) := rfl
  have hBridge3 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hInt4 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge8 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge10 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge9.trans hBridge8
  have hInt11 : (824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (353627162007436509505447464951642756075059616799862257237286074501162915204327591105259662019655666515401 : Int) * (812286289968334682281 : Int) * (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 : Int) = (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681 : Int) * 824150244600571943941482014843221693803818669655438544404810204153699211462148257655769678688462080524133291015625 * 60701759313087943981225 := rfl
  have hBridge15 : (q11EdgeS000G035082P03LogP5 * (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681) (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681 : Int) * 50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 = (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681 : Int) * 50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 := rfl
  have hBridge19 : (q11EdgeS000G035082P03LogP5 * (q11EdgeS000G035082P03LogY ^ 2)) = q11EdgeS000G035082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03LogY ^ 2) 5 q11EdgeS000G035082P03LogP5 q11EdgeS000G035082P03LogP6 q11EdgeS000G035082P03LogP5_exact hBridge19
def q11EdgeS000G035082P03LogPositive : QI := ⟨((634361220767 : Rat) / 549755813888), ((1268722441539 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P03LogPositive_exact : logPos q11EdgeS000G035082P03LogArgument q11EdgeS000G035082P03LogK = q11EdgeS000G035082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P03LogArgument q11EdgeS000G035082P03LogK q11EdgeS000G035082P03LogDown q11EdgeS000G035082P03LogUp q11EdgeS000G035082P03LogY q11EdgeS000G035082P03LogH0 q11EdgeS000G035082P03LogP6 q11EdgeS000G035082P03LogPositive
    q11EdgeS000G035082P03LogDown_exact q11EdgeS000G035082P03LogUp_exact q11EdgeS000G035082P03LogY_exact q11EdgeS000G035082P03LogH0_exact q11EdgeS000G035082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03LogDown = N3.frac (108938316813) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G035082P03LogUp = N3.frac (871506534505) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P03LogY = N3.frac (-28500636659) (246377270285) := rfl
  have hBridge7 : q11EdgeS000G035082P03LogH0 = N3.frac (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508) (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375) := rfl
  have hBridge8 : q11EdgeS000G035082P03LogP6 = N3.frac (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681) (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (108938316813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108938316812 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (246377270285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246377270284 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28500636659 : Int) * 1 < (0 : Int) * 246377270285 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28500636658 rfl
  have hBridge16 : q11EdgeS000G035082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082P03LogY) = N3.frac (28500636659) (246377270285) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28500636659) (246377270285))
  have hInt18 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28500636659 : Int) * (52154940176080623209594062726008809620339936687345393018180038912220750104308125214819283701098596883590009761103508 : Int) * (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) = (-1486448999930355324786922784637632152222412271593095129648704670483685193523322227329040727111651868913908587723474472398299772 : Int) * 246377270285 * 51921465409836032468313366935122966709640576188292628297503042861683050322115340232313489757373111073020397333984375 := rfl
  have hBridge22 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0) = N3.frac (-1486448999930355324786922784637632152222412271593095129648704670483685193523322227329040727111651868913908587723474472398299772) (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1486448999930355324786922784637632152222412271593095129648704670483685193523322227329040727111651868913908587723474472398299772 : Int) * (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) = (-2972897999860710649573845569275264304444824543186190259297409340967370387046644454658081454223303737827817175446948944796599544 : Int) * 1 * 12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) = N3.frac (-2972897999860710649573845569275264304444824543186190259297409340967370387046644454658081454223303737827817175446948944796599544) (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12325606807306153907076945575796323029597931152274354047005997821606579027211056741166332529941135554905682679216887954734831559291311008370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28500636659 : Int) * (287246495459051838277695893181264566198628252817080205264466726714358054354534222778603081372494042861425352249101117728309681 : Int) * (12325606807306153907076945575796323029597931152274354047005997821606579027211056741166332529941135554905682679216887954734831559291311008370361328125 : Int) = (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * 246377270285 * 50027369785566475016914101678193788133591631785678682891841334216552520350166995686609965112679816193238666310994792888570100586181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) = N3.frac (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779) (12325606807306153907076945575796323029597931152274354047005997821606579027211056741166332529941135554905682679216887954734831559291311008370361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (246377270285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28500636659 : Int) * (-28500636659 : Int) * (60701759313087943981225 : Int) = (812286289968334682281 : Int) * 246377270285 * 246377270285 := rfl
  have hBridge37 : (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) = N3.frac (812286289968334682281) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082P03LogY ^ 2) = (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogY) := pow_two q11EdgeS000G035082P03LogY
  have hBridge39 : (q11EdgeS000G035082P03LogY ^ 2) = N3.frac (812286289968334682281) (60701759313087943981225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 60701759313087943981225 - (812286289968334682281 : Int) * 1) * (60701759313087943981225 : Int) = (59889473023119609298944 : Int) * 1 * 60701759313087943981225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2)) = N3.frac (59889473023119609298944) (60701759313087943981225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12325606807306153907076945575796323029597931152274354047005997821606579027211056741166332529941135554905682679216887954734831559291311008370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60701759313087943981225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12160670542881335336679247415549181036892702193280115625142450329581495452913257964411839273277266624931092887373385376834511112000398950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59889473023119609298944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * 60701759313087943981225 * (12160670542881335336679247415549181036892702193280115625142450329581495452913257964411839273277266624931092887373385376834511112000398950400000000000 : Int) = (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * 12325606807306153907076945575796323029597931152274354047005997821606579027211056741166332529941135554905682679216887954734831559291311008370361328125 * (59889473023119609298944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))) = N3.frac (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779) (12160670542881335336679247415549181036892702193280115625142450329581495452913257964411839273277266624931092887373385376834511112000398950400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12160670542881335336679247415549181036892702193280115625142450329581495452913257964411839273277266624931092887373385376834511112000398950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * (6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 : Int) = (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * 1 * 12160670542881335336679247415549181036892702193280115625142450329581495452913257964411839273277266624931092887373385376834511112000398950400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2)))) = N3.frac (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779) (6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G035082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G035082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871506534505 : Int) * 137438953472 - (108938316813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G035082P03LogUp - q11EdgeS000G035082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871506534504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (108938316813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (871506534504 : Int) = (1 : Int) * 1099511627776 * (108938316813 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082P03LogUp - q11EdgeS000G035082P03LogDown) / q11EdgeS000G035082P03LogDown) = N3.frac (1) (871506534504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25537408140050804207026419572653280177474674605888242812799145692121140451117841725264862473882259912355295063484109291352473335200837795840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2972897999860710649573845569275264304444824543186190259297409340967370387046644454658081454223303737827817175446948944796599544 : Int) * 6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 - (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * 12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875) * (25537408140050804207026419572653280177474674605888242812799145692121140451117841725264862473882259912355295063484109291352473335200837795840000000000 : Int) = (-5934843152139193321956227694656813675218151041539408872865128601322925636013806262722524461923975728269383398959897810695180635735145862996033758323 : Int) * 12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 * 6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) = N3.frac (-5934843152139193321956227694656813675218151041539408872865128601322925636013806262722524461923975728269383398959897810695180635735145862996033758323) (25537408140050804207026419572653280177474674605888242812799145692121140451117841725264862473882259912355295063484109291352473335200837795840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25537408140050804207026419572653280177474674605888242812799145692121140451117841725264862473882259912355295063484109291352473335200837795840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5934843152139193321956227694656813675218151041539408872865128601322925636013806262722524461923975728269383398959897810695180635735145862996033758323 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 25537408140050804207026419572653280177474674605888242812799145692121140451117841725264862473882259912355295063484109291352473335200837795840000000000) * (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 : Int) = (1438843835450704612748373739917589186353554744565956231473624618571943158839588995814502616628905348667713119110642912141222382388778105899723625924585651897 : Int) * 25537408140050804207026419572653280177474674605888242812799145692121140451117841725264862473882259912355295063484109291352473335200837795840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogK : Rat) * L2.lo)) = N3.frac (1438843835450704612748373739917589186353554744565956231473624618571943158839588995814502616628905348667713119110642912141222382388778105899723625924585651897) (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2972897999860710649573845569275264304444824543186190259297409340967370387046644454658081454223303737827817175446948944796599544 : Int) * 6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 + (8186707998649529855398638995255697027378356657751596119503705181480967785588752652593927821775263752235456651302719415725337696413195779 : Int) * 12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875) * (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 : Int) = (-29674215760352124873837858219357325538290015932547153384700075969595472562446830666617894698210933672832355917205599874121188963215265131730814568897 : Int) * 12792268916872450468977678103453173228732173354746107934726946581742824759215067493361435356803894058428872805273161775341796875 * 6080335271440667668339623707774590518446351096640057812571225164790747726456628982205919636638633312465546443686692688417255556000199475200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) = N3.frac (-29674215760352124873837858219357325538290015932547153384700075969595472562446830666617894698210933672832355917205599874121188963215265131730814568897) (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871506534504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29674215760352124873837858219357325538290015932547153384700075969595472562446830666617894698210933672832355917205599874121188963215265131730814568897 : Int) * 871506534504 + (1 : Int) * 127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000) * (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 : Int) = (-29674215760205611869465579506376954898267758109387613619095710263027636993757432205221927259505813507592113741028531282545743613424304286930814568897 : Int) * 127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 * 871506534504 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogUp - q11EdgeS000G035082P03LogDown) / q11EdgeS000G035082P03LogDown)) = N3.frac (-29674215760205611869465579506376954898267758109387613619095710263027636993757432205221927259505813507592113741028531282545743613424304286930814568897) (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29674215760205611869465579506376954898267758109387613619095710263027636993757432205221927259505813507592113741028531282545743613424304286930814568897 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000) * (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 : Int) = (1438843835455493233261761757967468302758762374390526187987342191713016143355600622428876703099854992720520266361714986067528168676729923487251740729956827463 : Int) * 127687040700254021035132097863266400887373373029441214063995728460605702255589208626324312369411299561776475317420546456762366676004188979200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogUp - q11EdgeS000G035082P03LogDown) / q11EdgeS000G035082P03LogDown)) + ((q11EdgeS000G035082P03LogK : Rat) * L2.hi)) = N3.frac (1438843835455493233261761757967468302758762374390526187987342191713016143355600622428876703099854992720520266361714986067528168676729923487251740729956827463) (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268722441534 : Int) * 1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 ≤ (1438843835450704612748373739917589186353554744565956231473624618571943158839588995814502616628905348667713119110642912141222382388778105899723625924585651897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251008704137721802363340454522207434478333194760265386525926125452573319240204076373258397989283483003832246147154410571042867477585096866083135604572291072 rfl
  have hInt115 : (1438843835450704612748373739917589186353554744565956231473624618571943158839588995814502616628905348667713119110642912141222382388778105899723625924585651897 : Int) * 1099511627776 < ((1268722441534 : Int)+1) * 1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995935052700696371807871438673753511687422401230371469567782160295529241849534289118189964993248739279141145624530613420777119592768311133916864395427708927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogK : Rat) * L2.lo))) = N3.frac (1268722441534) 1099511627776 := root129_rdn_cert (1268722441534 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268722441539 : Int)-1) * 1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 < (1438843835455493233261761757967468302758762374390526187987342191713016143355600622428876703099854992720520266361714986067528168676729923487251740729956827463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528377612260853632395549320456790321483069016380860879628587470878550188993226269474287415088938770105118442869096862397246531917034330684349810047910412287 rfl
  have hInt119 : (1438843835455493233261761757967468302758762374390526187987342191713016143355600622428876703099854992720520266361714986067528168676729923487251740729956827463 : Int) * 1099511627776 ≤ (1268722441539 : Int) * 1246943756838418174171211893195960946165755595990636856093708285748102561089738365491448362982532222282973391771685023991819987070353408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718566144577564541775662572739170624682686579609775976465120814869552372096512096017160947893593452177854948902588161594573455153319077315650189952089587712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogUp - q11EdgeS000G035082P03LogDown) / q11EdgeS000G035082P03LogDown)) + ((q11EdgeS000G035082P03LogK : Rat) * L2.hi))) = N3.frac (1268722441539) 1099511627776 := root129_rup_cert (1268722441539 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082P03LogPositive.lo = N3.frac (634361220767) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G035082P03LogPositive.hi = N3.frac (1268722441539) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268722441534 : Int) * 549755813888 = (634361220767 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogK : Rat) * L2.lo))) = q11EdgeS000G035082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268722441539 : Int) * 1099511627776 = (1268722441539 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082P03LogY * q11EdgeS000G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P03LogY) * q11EdgeS000G035082P03LogP6) / ((1 : Rat) - (q11EdgeS000G035082P03LogY ^ 2))))) + ((q11EdgeS000G035082P03LogUp - q11EdgeS000G035082P03LogDown) / q11EdgeS000G035082P03LogDown)) + ((q11EdgeS000G035082P03LogK : Rat) * L2.hi))) = q11EdgeS000G035082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082P03LogValue : QI := ⟨((634361220767 : Rat) / 549755813888), ((1268722441539 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P03LogValue_exact : logI q11EdgeS000G035082P03LogArgument = q11EdgeS000G035082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P03LogArgument q11EdgeS000G035082P03LogK q11EdgeS000G035082P03LogPositive q11EdgeS000G035082P03LogValue q11EdgeS000G035082P03LogK_exact q11EdgeS000G035082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03LogArgument = N3.frac (496129288856492382920151386269491474001) (156481879475580380378424740001001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156481879475580380378424740001001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156481879475580380378424740001001562499 rfl
  have hInt7 : (0 : Int) * 156481879475580380378424740001001562500 < (496129288856492382920151386269491474001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496129288856492382920151386269491474000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P03LogPositive.lo = N3.frac (634361220767) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G035082P03LogPositive.hi = N3.frac (1268722441539) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082P03LogValue.lo = N3.frac (634361220767) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G035082P03LogValue.hi = N3.frac (1268722441539) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634361220767 : Int) * 549755813888 = (634361220767 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G035082P03LogPositive.lo = q11EdgeS000G035082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1268722441539 : Int) * 1099511627776 = (1268722441539 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082P03LogPositive.hi = q11EdgeS000G035082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P03AtanMagnitude : Rat := ((22260312546829205751 : Rat) / 779598726250000000)
def q11EdgeS000G035082P03AtanReduced : Rat := ((779598726250000000 : Rat) / 22260312546829205751)
def q11EdgeS000G035082P03AtanRatio : Rat := ((779598726250000000 : Rat) / 22260312546829205751)
def q11EdgeS000G035082P03AtanDown : Rat := ((1203343763 : Rat) / 34359738368)
def q11EdgeS000G035082P03AtanUp : Rat := ((38507000417 : Rat) / 1099511627776)
def q11EdgeS000G035082P03AtanIndex : Nat := 0
theorem q11EdgeS000G035082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P03AtanArgument = q11EdgeS000G035082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P03AtanArgument = N3.frac (22260312546829205751) (779598726250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (779598726250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779598726249999999 rfl
  have hInt5 : (0 : Int) * 779598726250000000 ≤ (22260312546829205751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22260312546829205751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P03AtanMagnitude = N3.frac (22260312546829205751) (779598726250000000) := rfl
  have hInt8 : (779598726250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (779598726250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22260312546829205751 : Int) * 779598726250000000 = (22260312546829205751 : Int) * 779598726250000000 := rfl
  have hBridge11 : q11EdgeS000G035082P03AtanArgument = q11EdgeS000G035082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P03AtanMagnitude = q11EdgeS000G035082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P03AtanMagnitude = N3.frac (22260312546829205751) (779598726250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (779598726250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779598726249999999 rfl
  have hInt5 : (1 : Int) * 779598726250000000 < (22260312546829205751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21480713820579205750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (779598726250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 779598726250000000 * (22260312546829205751 : Int) = (779598726250000000 : Int) * 1 * (22260312546829205751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P03AtanMagnitude) = N3.frac (779598726250000000) (22260312546829205751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P03AtanReduced = N3.frac (779598726250000000) (22260312546829205751) := rfl
  have hInt14 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (779598726250000000 : Int) * 22260312546829205751 = (779598726250000000 : Int) * 22260312546829205751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P03AtanMagnitude) = q11EdgeS000G035082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P03AtanIndex_exact : atIdx q11EdgeS000G035082P03AtanReduced = q11EdgeS000G035082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P03AtanReduced = N3.frac (779598726250000000) (22260312546829205751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (22260312546829205751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22260312546829205750 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (779598726250000000 : Int) * 8 < (1 : Int) * 22260312546829205751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16023522736829205750 rfl
  have hBridge13 : q11EdgeS000G035082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P03AtanIndex]
theorem q11EdgeS000G035082P03AtanRatio_exact : (q11EdgeS000G035082P03AtanReduced - (q11EdgeS000G035082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P03AtanReduced * ((q11EdgeS000G035082P03AtanIndex : Rat) / 4)) = q11EdgeS000G035082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P03AtanReduced = N3.frac (779598726250000000) (22260312546829205751) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((779598726250000000 : Int) * 1 - (0 : Int) * 22260312546829205751) * (22260312546829205751 : Int) = (779598726250000000 : Int) * 22260312546829205751 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P03AtanReduced - ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (779598726250000000) (22260312546829205751) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (779598726250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22260312546829205751 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P03AtanReduced * ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P03AtanReduced * ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (779598726250000000 : Int) * 1 * (22260312546829205751 : Int) = (779598726250000000 : Int) * 22260312546829205751 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P03AtanReduced - ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P03AtanReduced * ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (779598726250000000) (22260312546829205751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P03AtanRatio = N3.frac (779598726250000000) (22260312546829205751) := rfl
  have hInt35 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22260312546829205751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (779598726250000000 : Int) * 22260312546829205751 = (779598726250000000 : Int) * 22260312546829205751 := rfl
  have hBridge38 : ((q11EdgeS000G035082P03AtanReduced - ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P03AtanReduced * ((q11EdgeS000G035082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P03AtanDown_exact : rdn q11EdgeS000G035082P03AtanRatio = q11EdgeS000G035082P03AtanDown := by
  have hBridge1 : q11EdgeS000G035082P03AtanRatio = N3.frac (779598726250000000) (22260312546829205751) := rfl
  have hInt2 : 0 < (22260312546829205751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38507000416 : Int) * 22260312546829205751 ≤ (779598726250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10191474985293407584 rfl
  have hInt4 : (779598726250000000 : Int) * 1099511627776 < ((38507000416 : Int)+1) * 22260312546829205751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12068837561535798166 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P03AtanRatio) = N3.frac (38507000416) 1099511627776 := root129_rdn_cert (38507000416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38507000416 : Int) * 34359738368 = (1203343763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P03AtanRatio) = q11EdgeS000G035082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P03AtanUp_exact : rup q11EdgeS000G035082P03AtanRatio = q11EdgeS000G035082P03AtanUp := by
  have hBridge1 : q11EdgeS000G035082P03AtanRatio = N3.frac (779598726250000000) (22260312546829205751) := rfl
  have hInt2 : 0 < (22260312546829205751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38507000417 : Int)-1) * 22260312546829205751 < (779598726250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10191474985293407583 rfl
  have hInt4 : (779598726250000000 : Int) * 1099511627776 ≤ (38507000417 : Int) * 22260312546829205751 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12068837561535798167 rfl
  have hBridge5 : (rup q11EdgeS000G035082P03AtanRatio) = N3.frac (38507000417) 1099511627776 := root129_rup_cert (38507000417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P03AtanUp = N3.frac (38507000417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38507000417 : Int) * 1099511627776 = (38507000417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P03AtanRatio) = q11EdgeS000G035082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P03AtanH0 : Rat := ((7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS000G035082P03AtanH1 : Rat := ((2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS000G035082P03AtanH2 : Rat := ((1139336567708326704873827553931216961656712503119914408892026880157 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS000G035082P03AtanH3 : Rat := ((137854358479656106957451201078402790874596655 : Rat) / (693 * 2 ^ 140))
def q11EdgeS000G035082P03AtanH4 : Rat := ((12973475501983965336143 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G035082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P03AtanP1 : Rat := ((1448036211951000169 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G035082P03AtanP2 : Rat := ((2096808871121401884662640639438028561 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G035082P03AtanP3 : Rat := ((3036255174923887696872301576617549802872055597537826809 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G035082P03AtanP4 : Rat := ((4396607442013407738448225887717182583436904616137257220314449978251730721 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G035082P03AtanP5 : Rat := ((6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G035082P03AtanP6 : Rat := ((9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G035082P03AtanH6_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 6 0 = q11EdgeS000G035082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P03AtanH5_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 5 1 = q11EdgeS000G035082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1448036211951000169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH6)) = q11EdgeS000G035082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P03AtanDown ^ 2) 5 0 q11EdgeS000G035082P03AtanH6 q11EdgeS000G035082P03AtanH5 q11EdgeS000G035082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a52b3a2ed89818ef : q11EdgeS000G035082P03AtanH4 = N3.frac (12973475501983965336143) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanH4_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 4 2 = q11EdgeS000G035082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH4 = N3.frac (12973475501983965336143) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a52b3a2ed89818ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1448036211951000169 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-1448036211951000169 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH5) = N3.frac (-1448036211951000169) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-1448036211951000169 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12973475501983965336143 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH5)) = N3.frac (12973475501983965336143) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12973475501983965336143 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12973475501983965336143 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH5)) = q11EdgeS000G035082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P03AtanDown ^ 2) 4 1 q11EdgeS000G035082P03AtanH5 q11EdgeS000G035082P03AtanH4 q11EdgeS000G035082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae92cb4a94953d6e : q11EdgeS000G035082P03AtanH3 = N3.frac (137854358479656106957451201078402790874596655) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanH3_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 3 3 = q11EdgeS000G035082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH3 = N3.frac (137854358479656106957451201078402790874596655) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ae92cb4a94953d6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P03AtanH4 = N3.frac (12973475501983965336143) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a52b3a2ed89818ef
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1448036211951000169 : Int) * (12973475501983965336143 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-18786062321731961543007961944135134808167 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH4) = N3.frac (-18786062321731961543007961944135134808167) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-18786062321731961543007961944135134808167 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137854358479656106957451201078402790874596655 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH4)) = N3.frac (137854358479656106957451201078402790874596655) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137854358479656106957451201078402790874596655 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137854358479656106957451201078402790874596655 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH4)) = q11EdgeS000G035082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P03AtanDown ^ 2) 3 2 q11EdgeS000G035082P03AtanH4 q11EdgeS000G035082P03AtanH3 q11EdgeS000G035082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a70941bd8a72e41 : q11EdgeS000G035082P03AtanH2 = N3.frac (1139336567708326704873827553931216961656712503119914408892026880157) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanH2_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 2 4 = q11EdgeS000G035082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH2 = N3.frac (1139336567708326704873827553931216961656712503119914408892026880157) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7a70941bd8a72e41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P03AtanH3 = N3.frac (137854358479656106957451201078402790874596655) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ae92cb4a94953d6e
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1448036211951000169 : Int) * (137854358479656106957451201078402790874596655 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-199618103053816467913217916205387659264690352831287281711834695 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH3) = N3.frac (-199618103053816467913217916205387659264690352831287281711834695) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-199618103053816467913217916205387659264690352831287281711834695 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1139336567708326704873827553931216961656712503119914408892026880157 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH3)) = N3.frac (1139336567708326704873827553931216961656712503119914408892026880157) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1139336567708326704873827553931216961656712503119914408892026880157 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1139336567708326704873827553931216961656712503119914408892026880157 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH3)) = q11EdgeS000G035082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P03AtanDown ^ 2) 2 3 q11EdgeS000G035082P03AtanH3 q11EdgeS000G035082P03AtanH2 q11EdgeS000G035082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d9ea0e577e0b518 : q11EdgeS000G035082P03AtanH1 = N3.frac (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanH1_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 1 5 = q11EdgeS000G035082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH1 = N3.frac (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_7d9ea0e577e0b518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P03AtanH2 = N3.frac (1139336567708326704873827553931216961656712503119914408892026880157) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7a70941bd8a72e41
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1448036211951000169 : Int) * (1139336567708326704873827553931216961656712503119914408892026880157 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-1649800607641619623314111123304180691241762200645286649747766941774546030908849746533 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH2) = N3.frac (-1649800607641619623314111123304180691241762200645286649747766941774546030908849746533) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-1649800607641619623314111123304180691241762200645286649747766941774546030908849746533 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH2)) = N3.frac (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH2)) = q11EdgeS000G035082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P03AtanDown ^ 2) 1 4 q11EdgeS000G035082P03AtanH2 q11EdgeS000G035082P03AtanH1 q11EdgeS000G035082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3eec3c3f93e8c035 : q11EdgeS000G035082P03AtanH0 = N3.frac (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanH0_exact : hsum (-q11EdgeS000G035082P03AtanDown ^ 2) 0 6 = q11EdgeS000G035082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge8 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (-1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P03AtanH0 = N3.frac (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3eec3c3f93e8c035
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P03AtanH1 = N3.frac (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_7d9ea0e577e0b518
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1448036211951000169 : Int) * (2242132769913075457288664391257860156480738136904575860396095566306659903381106965646747 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-3246689442836133227637142793558925462828742277638049710891023963138602361055388493461779086092750591300243 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH1) = N3.frac (-3246689442836133227637142793558925462828742277638049710891023963138602361055388493461779086092750591300243) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-3246689442836133227637142793558925462828742277638049710891023963138602361055388493461779086092750591300243 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH1)) = N3.frac (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P03AtanDown ^ 2)) * q11EdgeS000G035082P03AtanH1)) = q11EdgeS000G035082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P03AtanDown ^ 2) 0 5 q11EdgeS000G035082P03AtanH1 q11EdgeS000G035082P03AtanH0 q11EdgeS000G035082P03AtanH1_exact hBridge33
theorem q11EdgeS000G035082P03AtanP0_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b8a27a130eec35e : q11EdgeS000G035082P03AtanP1 = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanP1_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP1 = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8b8a27a130eec35e
  have hBridge2 : q11EdgeS000G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge10 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1448036211951000169 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03AtanP0 * (q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448036211951000169 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1448036211951000169 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P03AtanP0 * (q11EdgeS000G035082P03AtanDown ^ 2)) = q11EdgeS000G035082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03AtanDown ^ 2) 0 q11EdgeS000G035082P03AtanP0 q11EdgeS000G035082P03AtanP1 q11EdgeS000G035082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae3f48c5372be814 : q11EdgeS000G035082P03AtanP2 = N3.frac (2096808871121401884662640639438028561) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanP2_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP2 = N3.frac (2096808871121401884662640639438028561) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ae3f48c5372be814
  have hBridge2 : q11EdgeS000G035082P03AtanP1 = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8b8a27a130eec35e
  have hBridge3 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge10 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448036211951000169 : Int) * (1448036211951000169 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (2096808871121401884662640639438028561 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03AtanP1 * (q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (2096808871121401884662640639438028561) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2096808871121401884662640639438028561 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (2096808871121401884662640639438028561 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P03AtanP1 * (q11EdgeS000G035082P03AtanDown ^ 2)) = q11EdgeS000G035082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03AtanDown ^ 2) 1 q11EdgeS000G035082P03AtanP1 q11EdgeS000G035082P03AtanP2 q11EdgeS000G035082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d27b5f6ca3f1353f : q11EdgeS000G035082P03AtanP3 = N3.frac (3036255174923887696872301576617549802872055597537826809) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanP3_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP3 = N3.frac (3036255174923887696872301576617549802872055597537826809) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d27b5f6ca3f1353f
  have hBridge2 : q11EdgeS000G035082P03AtanP2 = N3.frac (2096808871121401884662640639438028561) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ae3f48c5372be814
  have hBridge3 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge10 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2096808871121401884662640639438028561 : Int) * (1448036211951000169 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (3036255174923887696872301576617549802872055597537826809 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03AtanP2 * (q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (3036255174923887696872301576617549802872055597537826809) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3036255174923887696872301576617549802872055597537826809 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (3036255174923887696872301576617549802872055597537826809 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P03AtanP2 * (q11EdgeS000G035082P03AtanDown ^ 2)) = q11EdgeS000G035082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03AtanDown ^ 2) 2 q11EdgeS000G035082P03AtanP2 q11EdgeS000G035082P03AtanP3 q11EdgeS000G035082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b3920ce49c55d6e : q11EdgeS000G035082P03AtanP4 = N3.frac (4396607442013407738448225887717182583436904616137257220314449978251730721) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanP4_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP4 = N3.frac (4396607442013407738448225887717182583436904616137257220314449978251730721) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_2b3920ce49c55d6e
  have hBridge2 : q11EdgeS000G035082P03AtanP3 = N3.frac (3036255174923887696872301576617549802872055597537826809) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d27b5f6ca3f1353f
  have hBridge3 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge10 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3036255174923887696872301576617549802872055597537826809 : Int) * (1448036211951000169 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (4396607442013407738448225887717182583436904616137257220314449978251730721 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03AtanP3 * (q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (4396607442013407738448225887717182583436904616137257220314449978251730721) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4396607442013407738448225887717182583436904616137257220314449978251730721 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (4396607442013407738448225887717182583436904616137257220314449978251730721 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P03AtanP3 * (q11EdgeS000G035082P03AtanDown ^ 2)) = q11EdgeS000G035082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03AtanDown ^ 2) 3 q11EdgeS000G035082P03AtanP3 q11EdgeS000G035082P03AtanP4 q11EdgeS000G035082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91755f2940710392 : q11EdgeS000G035082P03AtanP5 = N3.frac (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanP5_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP5 = N3.frac (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_91755f2940710392
  have hBridge2 : q11EdgeS000G035082P03AtanP4 = N3.frac (4396607442013407738448225887717182583436904616137257220314449978251730721) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_2b3920ce49c55d6e
  have hBridge3 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge10 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4396607442013407738448225887717182583436904616137257220314449978251730721 : Int) * (1448036211951000169 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03AtanP4 * (q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P03AtanP4 * (q11EdgeS000G035082P03AtanDown ^ 2)) = q11EdgeS000G035082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03AtanDown ^ 2) 4 q11EdgeS000G035082P03AtanP4 q11EdgeS000G035082P03AtanP5 q11EdgeS000G035082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_179318cd1d2f6294 : q11EdgeS000G035082P03AtanP6 = N3.frac (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanP6_exact : (q11EdgeS000G035082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P03AtanP6 = N3.frac (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_179318cd1d2f6294
  have hBridge2 : q11EdgeS000G035082P03AtanP5 = N3.frac (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_91755f2940710392
  have hBridge3 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1203343763 : Int) * (1203343763 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1448036211951000169 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P03AtanDown ^ 2) = (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanDown) := pow_two q11EdgeS000G035082P03AtanDown
  have hBridge10 : (q11EdgeS000G035082P03AtanDown ^ 2) = N3.frac (1448036211951000169) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6366446785768671573162056493652271124684382378972156292019940118772180719888580371213491849 : Int) * (1448036211951000169 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P03AtanP5 * (q11EdgeS000G035082P03AtanDown ^ 2)) = N3.frac (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P03AtanP5 * (q11EdgeS000G035082P03AtanDown ^ 2)) = q11EdgeS000G035082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P03AtanDown ^ 2) 5 q11EdgeS000G035082P03AtanP5 q11EdgeS000G035082P03AtanP6 q11EdgeS000G035082P03AtanP5_exact hBridge19
def q11EdgeS000G035082P03AtanSeries : QI := ⟨((146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Rat) / (45045 * 2 ^ 455)), ((146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G035082P03AtanShifted : QI := ⟨((146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Rat) / (45045 * 2 ^ 455)), ((146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G035082P03AtanPositive : QI := ⟨((122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601 : Rat) / (859165191650390625 * 2 ^ 455)), ((122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS000G035082P03AtanValue : QI := ⟨((422154389393 : Rat) / 274877906944), ((844308778787 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a58978baa42fdc55 : q11EdgeS000G035082P03AtanSeries.lo = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2695fbad5f1f8b56 : q11EdgeS000G035082P03AtanSeries.hi = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanSeries_exact : atser q11EdgeS000G035082P03AtanRatio = q11EdgeS000G035082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P03AtanRatio q11EdgeS000G035082P03AtanDown q11EdgeS000G035082P03AtanUp q11EdgeS000G035082P03AtanH0 q11EdgeS000G035082P03AtanP6 q11EdgeS000G035082P03AtanSeries
    q11EdgeS000G035082P03AtanDown_exact q11EdgeS000G035082P03AtanUp_exact q11EdgeS000G035082P03AtanH0_exact q11EdgeS000G035082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03AtanDown = N3.frac (1203343763) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G035082P03AtanUp = N3.frac (38507000417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P03AtanH0 = N3.frac (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3eec3c3f93e8c035
  have hBridge7 : q11EdgeS000G035082P03AtanP6 = N3.frac (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_179318cd1d2f6294
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1203343763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1203343763 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1203343763 : Int) * (7943726014962761654503857259428172324397268945190456044039854304512549163285544471469152507440492753320471917 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (9559033155086283914202777492575164113052666319428524127721012000763878790870528527801536116724328048354887421538603671 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanH0) = N3.frac (9559033155086283914202777492575164113052666319428524127721012000763878790870528527801536116724328048354887421538603671) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1203343763 : Int) * (9218845487252087876500507035018791820783538897730674985659506306039134946156936200013539803299457622479122481 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) = N3.frac (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) / (13 : Rat)) = N3.frac (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((9559033155086283914202777492575164113052666319428524127721012000763878790870528527801536116724328048354887421538603671 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanH0) - ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) / (13 : Rat))) = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((9559033155086283914202777492575164113052666319428524127721012000763878790870528527801536116724328048354887421538603671 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (11093440219145495954914799406927485725335285305652102597773481355031362271373289995475213637852649151293060635224436003 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (146709087785712212855498412524249815547973202717125691167441746622909561502157017970011142359077921913517119318004852807608634845938467253947 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanH0) + ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) / (13 : Rat))) = N3.frac (146709087785712212855498412524249815547973202717125691167441746622909561502157017970011142359077921913517119318004852807608634845938467253947) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38507000417 : Int) * 34359738368 - (1203343763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G035082P03AtanUp - q11EdgeS000G035082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((146709087785712212855498412524249815547973202717125691167441746622909561502157017970011142359077921913517119318004852807608634845938467253947 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanH0) + ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P03AtanUp - q11EdgeS000G035082P03AtanDown)) = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P03AtanSeries.lo = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a58978baa42fdc55
  have hBridge52 : q11EdgeS000G035082P03AtanSeries.hi = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2695fbad5f1f8b56
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanH0) - ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) / (13 : Rat))) = q11EdgeS000G035082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanH0) + ((q11EdgeS000G035082P03AtanDown * q11EdgeS000G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P03AtanUp - q11EdgeS000G035082P03AtanDown)) = q11EdgeS000G035082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_16f696ea93d675e4 : q11EdgeS000G035082P03AtanShifted.lo = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95e8508abbd9f6dd : q11EdgeS000G035082P03AtanShifted.hi = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanShifted_exact : atanS q11EdgeS000G035082P03AtanReduced = q11EdgeS000G035082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P03AtanReduced q11EdgeS000G035082P03AtanRatio q11EdgeS000G035082P03AtanIndex q11EdgeS000G035082P03AtanSeries q11EdgeS000G035082P03AtanShifted
    q11EdgeS000G035082P03AtanIndex_exact q11EdgeS000G035082P03AtanRatio_exact q11EdgeS000G035082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03AtanSeries.lo = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a58978baa42fdc55
  have hBridge5 : q11EdgeS000G035082P03AtanSeries.hi = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2695fbad5f1f8b56
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P03AtanSeries.lo) = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P03AtanSeries.hi) = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P03AtanShifted.lo = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_16f696ea93d675e4
  have hBridge17 : q11EdgeS000G035082P03AtanShifted.hi = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_95e8508abbd9f6dd
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P03AtanSeries.lo) = q11EdgeS000G035082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P03AtanSeries.hi) = q11EdgeS000G035082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_48c898c7c176c050 : q11EdgeS000G035082P03AtanPositive.lo = N3.frac (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_034f62a9c356556e : q11EdgeS000G035082P03AtanPositive.hi = N3.frac (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P03AtanPositive_exact : atanP q11EdgeS000G035082P03AtanMagnitude = q11EdgeS000G035082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P03AtanMagnitude q11EdgeS000G035082P03AtanReduced q11EdgeS000G035082P03AtanShifted q11EdgeS000G035082P03AtanPositive
    q11EdgeS000G035082P03AtanReduced_exact q11EdgeS000G035082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03AtanMagnitude = N3.frac (22260312546829205751) (779598726250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (779598726250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779598726249999999 rfl
  have hInt7 : (1 : Int) * 779598726250000000 < (22260312546829205751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21480713820579205750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P03AtanShifted.lo = N3.frac (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_16f696ea93d675e4
  have hBridge24 : q11EdgeS000G035082P03AtanShifted.hi = N3.frac (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_95e8508abbd9f6dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (146709087789523702918110476286142810754416232667726713752289880705812218139998375904889816864382964855502012118767700314254033524314814328507 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P03AtanShifted.hi) = N3.frac (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (146709087785712212778620871805571528580413642827118215090868219454740490499586792179643801818461022244873888807685994189147724643833125753157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P03AtanShifted.lo) = N3.frac (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P03AtanPositive.lo = N3.frac (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_48c898c7c176c050
  have hBridge46 : q11EdgeS000G035082P03AtanPositive.hi = N3.frac (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_034f62a9c356556e
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P03AtanShifted.hi) = q11EdgeS000G035082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P03AtanShifted.lo) = q11EdgeS000G035082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P03AtanValue_exact : atanI q11EdgeS000G035082P03AtanArgument = q11EdgeS000G035082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P03AtanArgument q11EdgeS000G035082P03AtanMagnitude q11EdgeS000G035082P03AtanPositive q11EdgeS000G035082P03AtanValue
    q11EdgeS000G035082P03AtanMagnitude_exact q11EdgeS000G035082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03AtanArgument = N3.frac (22260312546829205751) (779598726250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (779598726250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779598726249999999 rfl
  have hInt7 : (0 : Int) * 779598726250000000 ≤ (22260312546829205751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22260312546829205751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P03AtanPositive.lo = N3.frac (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_48c898c7c176c050
  have hBridge10 : q11EdgeS000G035082P03AtanPositive.hi = N3.frac (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_034f62a9c356556e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688617557572 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56548163278905370978173958650675663475579439364839390186302491456479850856337807398053316765411494030849409768434499707546590088953351971634255310803173376 rfl
  have hInt13 : (122759800724804475606880792372336439768646173458520968041496205470623291846680663221957334806754879922658313560860843582774379173083605519498639840432255601 : Int) * 1099511627776 < ((1688617557572 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23384576798964776445640228181148467994048917793754950695972230277142943902129012563441497393283525038204661974129611583996540112123179228365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P03AtanPositive.lo) = N3.frac (1688617557572) 1099511627776 := root129_rdn_cert (1688617557572 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688617557574 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56548165330579139488824621302165472450172699811865157090177357025959908818307515564712510374103839331658421665454860080339555630617896723114070347121426431 rfl
  have hInt17 : (122759800724877174012345794292951530598500584317313276920993655675664305231245150839056807404927744238885544011946862206201663785040476837662707725324357007 : Int) * 1099511627776 ≤ (1688617557574 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23384574747291007934989565529658659019455657346729183792097364707662885940159304396782303784591179737395650077109251211203574570458634476885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS000G035082P03AtanPositive.hi) = N3.frac (1688617557574) 1099511627776 := root129_rup_cert (1688617557574 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P03AtanValue.lo = N3.frac (422154389393) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G035082P03AtanValue.hi = N3.frac (844308778787) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688617557572 : Int) * 274877906944 = (422154389393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P03AtanPositive.lo) = q11EdgeS000G035082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688617557574 : Int) * 549755813888 = (844308778787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P03AtanPositive.hi) = q11EdgeS000G035082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P03 : EV := ⟨⟨((-361250020459 : Rat) / 549755813888), ((-45156252557 : Rat) / 68719476736)⟩, ⟨((634361220767 : Rat) / 1099511627776), ((1268722441539 : Rat) / 2199023255552)⟩, ⟨((422154389393 : Rat) / 274877906944), ((844308778787 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G035082P03AtU_exact : edge q11EdgeS000G035082P03U q11EdgeS000G035082Y = q11EdgeS000G035082P03 := by
  refine q11Edge082_exact q11EdgeS000G035082P03U q11EdgeS000G035082Y q11EdgeS000G035082P03LogArgument q11EdgeS000G035082P03AtanArgument q11EdgeS000G035082P03LogValue q11EdgeS000G035082P03AtanValue q11EdgeS000G035082P03
    q11EdgeS000G035082P03LogArgument_exact q11EdgeS000G035082P03AtanArgument_exact q11EdgeS000G035082P03LogValue_exact q11EdgeS000G035082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P03U = N3.frac (22260312546829205751) (12509271740416401250) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (12509271740416401250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12509271740416401249 rfl
  have hInt18 : (0 : Int) * 12509271740416401250 ≤ (22260312546829205751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22260312546829205751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P03LogValue.lo = N3.frac (634361220767) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G035082P03LogValue.hi = N3.frac (1268722441539) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634361220767 : Int) * (1099511627776 : Int) = (634361220767 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) = N3.frac (634361220767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1268722441539 : Int) * (2199023255552 : Int) = (1268722441539 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) = N3.frac (1268722441539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P03AtanValue.lo = N3.frac (422154389393) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G035082P03AtanValue.hi = N3.frac (844308778787) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634361220767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465150407009 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465150407009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22260312546829205751 : Int) * (-465150407009 : Int) * (13754089733597553866435461120000 : Int) = (-10354393441305154427485853508759 : Int) * 12509271740416401250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) - (1 : Rat))) = N3.frac (-10354393441305154427485853508759) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (422154389393 : Int) * (42981530417492355832610816 : Int) = (4113887803145366383328125 : Int) * 10007417392333121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.lo) = N3.frac (4113887803145366383328125) (42981530417492355832610816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10354393441305154427485853508759 : Int) * 42981530417492355832610816 + (4113887803145366383328125 : Int) * 13754089733597553866435461120000) * (13754089733597553866435461120000 : Int) = (-9037949344298637184820853508759 : Int) * 13754089733597553866435461120000 * 42981530417492355832610816 := rfl
  have hBridge57 : ((q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.lo)) = N3.frac (-9037949344298637184820853508759) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1268722441539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930300814013 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) - (1 : Rat)) = N3.frac (-930300814013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12509271740416401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22260312546829205751 : Int) * (-930300814013 : Int) * (27508179467195107732870922240000 : Int) = (-20708786882499007292237560988763 : Int) * 12509271740416401250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) - (1 : Rat))) = N3.frac (-20708786882499007292237560988763) (27508179467195107732870922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (844308778787 : Int) * (85963060834984711665221632 : Int) = (8227775606300477750734375 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.hi) = N3.frac (8227775606300477750734375) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20708786882499007292237560988763 : Int) * 85963060834984711665221632 + (8227775606300477750734375 : Int) * 27508179467195107732870922240000) * (27508179467195107732870922240000 : Int) = (-18075898688482854412002560988763 : Int) * 27508179467195107732870922240000 * 85963060834984711665221632 := rfl
  have hBridge77 : ((q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.hi)) = N3.frac (-18075898688482854412002560988763) (27508179467195107732870922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13754089733597553866435461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-722500040918 : Int) * 13754089733597553866435461120000 ≤ (-9037949344298637184820853508759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7249951703510965640948944470016 rfl
  have hInt80 : (-9037949344298637184820853508759 : Int) * 1099511627776 < ((-722500040918 : Int)+1) * 13754089733597553866435461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6504138030086588225486516649983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.lo))) = N3.frac (-722500040918) 1099511627776 := root129_rdn_cert (-722500040918 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27508179467195107732870922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-722500040912 : Int)-1) * 27508179467195107732870922240000 < (-18075898688482854412002560988763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765079944924808712519430438911 rfl
  have hInt84 : (-18075898688482854412002560988763 : Int) * 1099511627776 ≤ (-722500040912 : Int) * 27508179467195107732870922240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24743099522270299020351491801088 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.hi))) = N3.frac (-722500040912) 1099511627776 := root129_rup_cert (-722500040912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P03.g.lo = N3.frac (-361250020459) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-722500040918 : Int) * 549755813888 = (-361250020459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.lo))) = q11EdgeS000G035082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P03.g.hi = N3.frac (-45156252557) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-722500040912 : Int) * 68719476736 = (-45156252557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P03AtanValue.hi))) = q11EdgeS000G035082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P03.l.lo = N3.frac (634361220767) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634361220767 : Int) * 1099511627776 = (634361220767 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.lo) = q11EdgeS000G035082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P03.l.hi = N3.frac (1268722441539) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1268722441539 : Int) * 2199023255552 = (1268722441539 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P03LogValue.hi) = q11EdgeS000G035082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P03.a.lo = N3.frac (422154389393) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422154389393 : Int) * 274877906944 = (422154389393 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G035082P03AtanValue.lo = q11EdgeS000G035082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P03.a.hi = N3.frac (844308778787) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844308778787 : Int) * 549755813888 = (844308778787 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G035082P03AtanValue.hi = q11EdgeS000G035082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P03_exact : edge (q11EdgeS000G035082X - pinnedEdge 3) q11EdgeS000G035082Y = q11EdgeS000G035082P03 := by
  rw [q11EdgeS000G035082P03U_exact]
  exact q11EdgeS000G035082P03AtU_exact

end Li2Lean.P0.Q11Data
end
