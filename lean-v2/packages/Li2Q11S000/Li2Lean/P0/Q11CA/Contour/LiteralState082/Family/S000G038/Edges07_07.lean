/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082P07U : Rat := ((50011227256050135323 : Rat) / 39096581119785025625)
def q11EdgeS000G038082P07LogArgument : Rat := ((2508104289166629950727655847176612314329 : Rat) / 1528542655255930928218228613981906640625)
def q11EdgeS000G038082P07AtanArgument : Rat := ((50011227256050135323 : Rat) / 2642241001562500000)
theorem q11EdgeS000G038082P07U_exact : q11EdgeS000G038082X - pinnedEdge 7 = q11EdgeS000G038082P07U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (36 : Int) * 312772648958280205000) * (39096581119785025625 : Int) = (50011227256050135323 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 7) = N3.frac (50011227256050135323) (39096581119785025625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P07U = N3.frac (50011227256050135323) (39096581119785025625) := rfl
  have hInt9 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50011227256050135323 : Int) * 39096581119785025625 = (50011227256050135323 : Int) * 39096581119785025625 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 7) = q11EdgeS000G038082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P07LogArgument_exact : q11EdgeS000G038082P07U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P07LogArgument := by
  have hBridge1 : q11EdgeS000G038082P07U = N3.frac (50011227256050135323) (39096581119785025625) := rfl
  have hInt2 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50011227256050135323 : Int) * (50011227256050135323 : Int) * (1528542655255930928218228613981906640625 : Int) = (2501122851656291947600214440926612314329 : Int) * 39096581119785025625 * 39096581119785025625 := rfl
  have hBridge6 : (q11EdgeS000G038082P07U * q11EdgeS000G038082P07U) = N3.frac (2501122851656291947600214440926612314329) (1528542655255930928218228613981906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07U ^ 2) = (q11EdgeS000G038082P07U * q11EdgeS000G038082P07U) := pow_two q11EdgeS000G038082P07U
  have hBridge8 : (q11EdgeS000G038082P07U ^ 2) = N3.frac (2501122851656291947600214440926612314329) (1528542655255930928218228613981906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2501122851656291947600214440926612314329 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 1528542655255930928218228613981906640625) * (1528542655255930928218228613981906640625 : Int) = (2508104289166629950727655847176612314329 : Int) * 1528542655255930928218228613981906640625 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P07U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P07LogArgument = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := rfl
  have hInt23 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2508104289166629950727655847176612314329 : Int) * 1528542655255930928218228613981906640625 = (2508104289166629950727655847176612314329 : Int) * 1528542655255930928218228613981906640625 := rfl
  have hBridge26 : ((q11EdgeS000G038082P07U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P07AtanArgument_exact : q11EdgeS000G038082P07U / q11EdgeS000G038082Y = q11EdgeS000G038082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P07U = N3.frac (50011227256050135323) (39096581119785025625) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2642241001562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50011227256050135323 : Int) * 62554529791656041 * (2642241001562500000 : Int) = (50011227256050135323 : Int) * 39096581119785025625 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P07U / q11EdgeS000G038082Y) = N3.frac (50011227256050135323) (2642241001562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P07AtanArgument = N3.frac (50011227256050135323) (2642241001562500000) := rfl
  have hInt10 : (2642241001562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2642241001562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50011227256050135323 : Int) * 2642241001562500000 = (50011227256050135323 : Int) * 2642241001562500000 := rfl
  have hBridge13 : (q11EdgeS000G038082P07U / q11EdgeS000G038082Y) = q11EdgeS000G038082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P07LogK : Int := 1
def q11EdgeS000G038082P07LogDown : Rat := ((902065055277 : Rat) / 1099511627776)
def q11EdgeS000G038082P07LogUp : Rat := ((451032527639 : Rat) / 549755813888)
def q11EdgeS000G038082P07LogY : Rat := ((-197446572499 : Rat) / 2001576683053)
theorem q11EdgeS000G038082P07LogK_exact : logRed q11EdgeS000G038082P07LogArgument = q11EdgeS000G038082P07LogK := by
  have hBridge1 : q11EdgeS000G038082P07LogArgument = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := rfl
  have hInt2 : (1528542655255930928218228613981906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (629285577979250897941388358626557199144 : Int) * 2508104289166629950727655847176612314329 + (-1032561212350463720272962077087323658583 : Int) * 1528542655255930928218228613981906640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P07LogArgument.num = (2508104289166629950727655847176612314329 : Int) ∧ q11EdgeS000G038082P07LogArgument.den = (1528542655255930928218228613981906640625 : Nat) := N3.canonical hInt2 (629285577979250897941388358626557199144) (-1032561212350463720272962077087323658583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2508104289166629950727655847176612314329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2508104289166629950727655847176612314329 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2508104289166629950727655847176612314329 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1528542655255930928218228613981906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1528542655255930928218228613981906640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1528542655255930928218228613981906640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2508104289166629950727655847176612314329 : Int) * 1 * (1528542655255930928218228613981906640625 : Int) = (2508104289166629950727655847176612314329 : Int) * 1528542655255930928218228613981906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P07LogArgument / pow2z (0 : Int)) = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1528542655255930928218228613981906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1528542655255930928218228613981906640624 rfl
  have hInt41 : (4 : Int) * 1528542655255930928218228613981906640625 < (2508104289166629950727655847176612314329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1410142246476166139310053085602210380486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2508104289166629950727655847176612314329 : Int) - (Nat.log2 1528542655255930928218228613981906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G038082P07LogDown_exact : rdn (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK) = q11EdgeS000G038082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogArgument = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := rfl
  have hInt10 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3057085310511861856436457227963813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2508104289166629950727655847176612314329 : Int) * 1 * (3057085310511861856436457227963813281250 : Int) = (2508104289166629950727655847176612314329 : Int) * 1528542655255930928218228613981906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK) = N3.frac (2508104289166629950727655847176612314329) (3057085310511861856436457227963813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3057085310511861856436457227963813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902065055277 : Int) * 3057085310511861856436457227963813281250 ≤ (2508104289166629950727655847176612314329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181324934258928608657881778677361546054 rfl
  have hInt18 : (2508104289166629950727655847176612314329 : Int) * 1099511627776 < ((902065055277 : Int)+1) * 3057085310511861856436457227963813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2875760376252933247778575449286451735195 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK)) = N3.frac (902065055277) 1099511627776 := root129_rdn_cert (902065055277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P07LogDown = N3.frac (902065055277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902065055277 : Int) * 1099511627776 = (902065055277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK)) = q11EdgeS000G038082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P07LogUp_exact : rup (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK) = q11EdgeS000G038082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogArgument = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := rfl
  have hInt10 : (1528542655255930928218228613981906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3057085310511861856436457227963813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2508104289166629950727655847176612314329 : Int) * 1 * (3057085310511861856436457227963813281250 : Int) = (2508104289166629950727655847176612314329 : Int) * 1528542655255930928218228613981906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK) = N3.frac (2508104289166629950727655847176612314329) (3057085310511861856436457227963813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3057085310511861856436457227963813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902065055278 : Int)-1) * 3057085310511861856436457227963813281250 < (2508104289166629950727655847176612314329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181324934258928608657881778677361546053 rfl
  have hInt18 : (2508104289166629950727655847176612314329 : Int) * 1099511627776 ≤ (902065055278 : Int) * 3057085310511861856436457227963813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2875760376252933247778575449286451735196 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK)) = N3.frac (902065055278) 1099511627776 := root129_rup_cert (902065055278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P07LogUp = N3.frac (451032527639) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902065055278 : Int) * 549755813888 = (451032527639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P07LogArgument / pow2z q11EdgeS000G038082P07LogK)) = q11EdgeS000G038082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P07LogY_exact : logCoordinate q11EdgeS000G038082P07LogDown = q11EdgeS000G038082P07LogY := by
  have hBridge1 : q11EdgeS000G038082P07LogDown = N3.frac (902065055277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902065055277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197446572499 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P07LogDown - (1 : Rat)) = N3.frac (-197446572499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902065055277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001576683053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P07LogDown + (1 : Rat)) = N3.frac (2001576683053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197446572499 : Int) * 1099511627776 * (2001576683053 : Int) = (-197446572499 : Int) * 1099511627776 * (2001576683053 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P07LogDown - (1 : Rat)) / (q11EdgeS000G038082P07LogDown + (1 : Rat))) = N3.frac (-197446572499) (2001576683053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P07LogDown = ((q11EdgeS000G038082P07LogDown - (1 : Rat)) / (q11EdgeS000G038082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P07LogDown = N3.frac (-197446572499) (2001576683053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt23 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197446572499 : Int) * 2001576683053 = (-197446572499 : Int) * 2001576683053 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P07LogDown = q11EdgeS000G038082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P07LogH0 : Rat := ((326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092 : Rat) / 325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435)
def q11EdgeS000G038082P07LogH1 : Rat := ((27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657 : Rat) / 81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715)
def q11EdgeS000G038082P07LogH2 : Rat := ((4079481920007142344134643799247788788711713539064566052463073561689825726752 : Rat) / 20255545924972617828117760077547154657909671710763905363560424192029867665635)
def q11EdgeS000G038082P07LogH3 : Rat := ((145556632443446982101338995662648007023259154313725 : Rat) / 1011182353736004660178765225105586232639180092832303)
def q11EdgeS000G038082P07LogH4 : Rat := ((4038206158225488323577628 : Rat) / 36056782963273046556607281)
def q11EdgeS000G038082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P07LogP1 : Rat := ((38985148991602863105001 : Rat) / 4006309218141449617400809)
def q11EdgeS000G038082P07LogP2 : Rat := ((1519841841897473734020645168331353446751210001 : Rat) / 16050513551365153336170876588977559248240953854481)
def q11EdgeS000G038082P07LogP3 : Rat := ((59251260650045136239220707306131616732294814851443476968156664315001 : Rat) / 64303320396738469295611936754117951294951338764329858297017219657237675129)
def q11EdgeS000G038082P07LogP4 : Rat := ((2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001 : Rat) / 257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361)
def q11EdgeS000G038082P07LogP5 : Rat := ((90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001 : Rat) / 1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049)
def q11EdgeS000G038082P07LogP6 : Rat := ((3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001 : Rat) / 4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641)
theorem q11EdgeS000G038082P07LogH6_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 6 0 = q11EdgeS000G038082P07LogH6 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P07LogH5_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 5 1 = q11EdgeS000G038082P07LogH5 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38985148991602863105001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4006309218141449617400809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH6)) = q11EdgeS000G038082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 5 0 q11EdgeS000G038082P07LogH6 q11EdgeS000G038082P07LogH5 q11EdgeS000G038082P07LogH6_exact hBridge32
theorem q11EdgeS000G038082P07LogH4_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 4 2 = q11EdgeS000G038082P07LogH4 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH4 = N3.frac (4038206158225488323577628) (36056782963273046556607281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38985148991602863105001 : Int) * (1 : Int) * (4006309218141449617400809 : Int) = (3544104453782078464091 : Int) * 4006309218141449617400809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH5) = N3.frac (3544104453782078464091) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36056782963273046556607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4006309218141449617400809 + (3544104453782078464091 : Int) * 9) * (36056782963273046556607281 : Int) = (4038206158225488323577628 : Int) * 9 * 4006309218141449617400809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH5)) = N3.frac (4038206158225488323577628) (36056782963273046556607281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36056782963273046556607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36056782963273046556607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4038206158225488323577628 : Int) * 36056782963273046556607281 = (4038206158225488323577628 : Int) * 36056782963273046556607281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH5)) = q11EdgeS000G038082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 4 1 q11EdgeS000G038082P07LogH5 q11EdgeS000G038082P07LogH4 q11EdgeS000G038082P07LogH5_exact hBridge32
theorem q11EdgeS000G038082P07LogH3_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 3 3 = q11EdgeS000G038082P07LogH3 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH3 = N3.frac (145556632443446982101338995662648007023259154313725) (1011182353736004660178765225105586232639180092832303) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P07LogH4 = N3.frac (4038206158225488323577628) (36056782963273046556607281) := rfl
  have hInt19 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36056782963273046556607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144454621962286380025537889300798033234168584690329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38985148991602863105001 : Int) * (4038206158225488323577628 : Int) * (144454621962286380025537889300798033234168584690329 : Int) = (157430068737228867971586623121424827012938517628 : Int) * 4006309218141449617400809 * 36056782963273046556607281 := rfl
  have hBridge23 : ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH4) = N3.frac (157430068737228867971586623121424827012938517628) (144454621962286380025537889300798033234168584690329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144454621962286380025537889300798033234168584690329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1011182353736004660178765225105586232639180092832303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144454621962286380025537889300798033234168584690329 + (157430068737228867971586623121424827012938517628 : Int) * 7) * (1011182353736004660178765225105586232639180092832303 : Int) = (145556632443446982101338995662648007023259154313725 : Int) * 7 * 144454621962286380025537889300798033234168584690329 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH4)) = N3.frac (145556632443446982101338995662648007023259154313725) (1011182353736004660178765225105586232639180092832303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1011182353736004660178765225105586232639180092832303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011182353736004660178765225105586232639180092832303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145556632443446982101338995662648007023259154313725 : Int) * 1011182353736004660178765225105586232639180092832303 = (145556632443446982101338995662648007023259154313725 : Int) * 1011182353736004660178765225105586232639180092832303 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH4)) = q11EdgeS000G038082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 3 2 q11EdgeS000G038082P07LogH4 q11EdgeS000G038082P07LogH3 q11EdgeS000G038082P07LogH4_exact hBridge32
theorem q11EdgeS000G038082P07LogH2_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 2 4 = q11EdgeS000G038082P07LogH2 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH2 = N3.frac (4079481920007142344134643799247788788711713539064566052463073561689825726752) (20255545924972617828117760077547154657909671710763905363560424192029867665635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P07LogH3 = N3.frac (145556632443446982101338995662648007023259154313725) (1011182353736004660178765225105586232639180092832303) := rfl
  have hInt19 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1011182353736004660178765225105586232639180092832303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4051109184994523565623552015509430931581934342152781072712084838405973533127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38985148991602863105001 : Int) * (145556632443446982101338995662648007023259154313725 : Int) * (4051109184994523565623552015509430931581934342152781072712084838405973533127 : Int) = (5674547002523755702218356747671571425955839382356995950197744656770438725 : Int) * 4006309218141449617400809 * 1011182353736004660178765225105586232639180092832303 := rfl
  have hBridge23 : ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH3) = N3.frac (5674547002523755702218356747671571425955839382356995950197744656770438725) (4051109184994523565623552015509430931581934342152781072712084838405973533127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4051109184994523565623552015509430931581934342152781072712084838405973533127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20255545924972617828117760077547154657909671710763905363560424192029867665635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4051109184994523565623552015509430931581934342152781072712084838405973533127 + (5674547002523755702218356747671571425955839382356995950197744656770438725 : Int) * 5) * (20255545924972617828117760077547154657909671710763905363560424192029867665635 : Int) = (4079481920007142344134643799247788788711713539064566052463073561689825726752 : Int) * 5 * 4051109184994523565623552015509430931581934342152781072712084838405973533127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH3)) = N3.frac (4079481920007142344134643799247788788711713539064566052463073561689825726752) (20255545924972617828117760077547154657909671710763905363560424192029867665635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20255545924972617828117760077547154657909671710763905363560424192029867665635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20255545924972617828117760077547154657909671710763905363560424192029867665635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4079481920007142344134643799247788788711713539064566052463073561689825726752 : Int) * 20255545924972617828117760077547154657909671710763905363560424192029867665635 = (4079481920007142344134643799247788788711713539064566052463073561689825726752 : Int) * 20255545924972617828117760077547154657909671710763905363560424192029867665635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH3)) = q11EdgeS000G038082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 2 3 q11EdgeS000G038082P07LogH3 q11EdgeS000G038082P07LogH2 q11EdgeS000G038082P07LogH3_exact hBridge32
theorem q11EdgeS000G038082P07LogH1_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 1 5 = q11EdgeS000G038082P07LogH1 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH1 = N3.frac (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657) (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P07LogH2 = N3.frac (4079481920007142344134643799247788788711713539064566052463073561689825726752) (20255545924972617828117760077547154657909671710763905363560424192029867665635) := rfl
  have hInt19 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20255545924972617828117760077547154657909671710763905363560424192029867665635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38985148991602863105001 : Int) * (4079481920007142344134643799247788788711713539064566052463073561689825726752 : Int) * (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) = (159039210460028557207325030416071336696453224524690186686853360127675431677547774965332282110686752 : Int) * 4006309218141449617400809 * 20255545924972617828117760077547154657909671710763905363560424192029867665635 := rfl
  have hBridge23 : ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH2) = N3.frac (159039210460028557207325030416071336696453224524690186686853360127675431677547774965332282110686752) (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 + (159039210460028557207325030416071336696453224524690186686853360127675431677547774965332282110686752 : Int) * 3) * (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) = (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657 : Int) * 3 * 81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH2)) = N3.frac (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657) (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657 : Int) * 81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 = (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657 : Int) * 81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH2)) = q11EdgeS000G038082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 1 4 q11EdgeS000G038082P07LogH2 q11EdgeS000G038082P07LogH1 q11EdgeS000G038082P07LogH2_exact hBridge32
theorem q11EdgeS000G038082P07LogH0_exact : hsum (q11EdgeS000G038082P07LogY ^ 2) 0 6 = q11EdgeS000G038082P07LogH0 := by
  have hBridge1 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt2 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge6 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge8 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P07LogH0 = N3.frac (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092) (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P07LogH1 = N3.frac (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657) (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715) := rfl
  have hInt19 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38985148991602863105001 : Int) * (27209032663028453365111063171118251172893833561494673678379245206907308386123244980724683629107519657 : Int) * (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) = (1060748192285553073626457080120159532721183208307457800591949671041675017566469349088002420122236709354373368449896662504657 : Int) * 4006309218141449617400809 * 81149980357705274423711214422106539508592141010909950475077175540338898863337091617278054040990498715 := rfl
  have hBridge23 : ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH1) = N3.frac (1060748192285553073626457080120159532721183208307457800591949671041675017566469349088002420122236709354373368449896662504657) (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 + (1060748192285553073626457080120159532721183208307457800591949671041675017566469349088002420122236709354373368449896662504657 : Int) * 1) * (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) = (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092 : Int) * 1 * 325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH1)) = N3.frac (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092) (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092 : Int) * 325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 = (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092 : Int) * 325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P07LogY ^ 2) * q11EdgeS000G038082P07LogH1)) = q11EdgeS000G038082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 0 5 q11EdgeS000G038082P07LogH1 q11EdgeS000G038082P07LogH0 q11EdgeS000G038082P07LogH1_exact hBridge32
theorem q11EdgeS000G038082P07LogP0_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P07LogP0 := by
  have hBridge1 : q11EdgeS000G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P07LogP1_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P07LogP1 := by
  have hBridge1 : q11EdgeS000G038082P07LogP1 = N3.frac (38985148991602863105001) (4006309218141449617400809) := rfl
  have hBridge2 : q11EdgeS000G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt4 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge8 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge10 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38985148991602863105001 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 1 * 4006309218141449617400809 := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogP0 * (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38985148991602863105001 : Int) * 4006309218141449617400809 = (38985148991602863105001 : Int) * 4006309218141449617400809 := rfl
  have hBridge19 : (q11EdgeS000G038082P07LogP0 * (q11EdgeS000G038082P07LogY ^ 2)) = q11EdgeS000G038082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 0 q11EdgeS000G038082P07LogP0 q11EdgeS000G038082P07LogP1 q11EdgeS000G038082P07LogP0_exact hBridge19
theorem q11EdgeS000G038082P07LogP2_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P07LogP2 := by
  have hBridge1 : q11EdgeS000G038082P07LogP2 = N3.frac (1519841841897473734020645168331353446751210001) (16050513551365153336170876588977559248240953854481) := rfl
  have hBridge2 : q11EdgeS000G038082P07LogP1 = N3.frac (38985148991602863105001) (4006309218141449617400809) := rfl
  have hBridge3 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt4 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge8 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge10 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge9.trans hBridge8
  have hInt11 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16050513551365153336170876588977559248240953854481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38985148991602863105001 : Int) * (38985148991602863105001 : Int) * (16050513551365153336170876588977559248240953854481 : Int) = (1519841841897473734020645168331353446751210001 : Int) * 4006309218141449617400809 * 4006309218141449617400809 := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogP1 * (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (1519841841897473734020645168331353446751210001) (16050513551365153336170876588977559248240953854481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16050513551365153336170876588977559248240953854481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16050513551365153336170876588977559248240953854481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1519841841897473734020645168331353446751210001 : Int) * 16050513551365153336170876588977559248240953854481 = (1519841841897473734020645168331353446751210001 : Int) * 16050513551365153336170876588977559248240953854481 := rfl
  have hBridge19 : (q11EdgeS000G038082P07LogP1 * (q11EdgeS000G038082P07LogY ^ 2)) = q11EdgeS000G038082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 1 q11EdgeS000G038082P07LogP1 q11EdgeS000G038082P07LogP2 q11EdgeS000G038082P07LogP1_exact hBridge19
theorem q11EdgeS000G038082P07LogP3_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P07LogP3 := by
  have hBridge1 : q11EdgeS000G038082P07LogP3 = N3.frac (59251260650045136239220707306131616732294814851443476968156664315001) (64303320396738469295611936754117951294951338764329858297017219657237675129) := rfl
  have hBridge2 : q11EdgeS000G038082P07LogP2 = N3.frac (1519841841897473734020645168331353446751210001) (16050513551365153336170876588977559248240953854481) := rfl
  have hBridge3 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt4 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge8 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge10 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge9.trans hBridge8
  have hInt11 : (16050513551365153336170876588977559248240953854481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64303320396738469295611936754117951294951338764329858297017219657237675129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1519841841897473734020645168331353446751210001 : Int) * (38985148991602863105001 : Int) * (64303320396738469295611936754117951294951338764329858297017219657237675129 : Int) = (59251260650045136239220707306131616732294814851443476968156664315001 : Int) * 16050513551365153336170876588977559248240953854481 * 4006309218141449617400809 := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogP2 * (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (59251260650045136239220707306131616732294814851443476968156664315001) (64303320396738469295611936754117951294951338764329858297017219657237675129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64303320396738469295611936754117951294951338764329858297017219657237675129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64303320396738469295611936754117951294951338764329858297017219657237675129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59251260650045136239220707306131616732294814851443476968156664315001 : Int) * 64303320396738469295611936754117951294951338764329858297017219657237675129 = (59251260650045136239220707306131616732294814851443476968156664315001 : Int) * 64303320396738469295611936754117951294951338764329858297017219657237675129 := rfl
  have hBridge19 : (q11EdgeS000G038082P07LogP2 * (q11EdgeS000G038082P07LogY ^ 2)) = q11EdgeS000G038082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 2 q11EdgeS000G038082P07LogP2 q11EdgeS000G038082P07LogP3 q11EdgeS000G038082P07LogP2_exact hBridge19
theorem q11EdgeS000G038082P07LogP4_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P07LogP4 := by
  have hBridge1 : q11EdgeS000G038082P07LogP4 = N3.frac (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001) (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361) := rfl
  have hBridge2 : q11EdgeS000G038082P07LogP3 = N3.frac (59251260650045136239220707306131616732294814851443476968156664315001) (64303320396738469295611936754117951294951338764329858297017219657237675129) := rfl
  have hBridge3 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt4 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge8 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge10 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge9.trans hBridge8
  have hInt11 : (64303320396738469295611936754117951294951338764329858297017219657237675129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59251260650045136239220707306131616732294814851443476968156664315001 : Int) * (38985148991602863105001 : Int) * (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 : Int) = (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001 : Int) * 64303320396738469295611936754117951294951338764329858297017219657237675129 * 4006309218141449617400809 := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogP3 * (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001) (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001 : Int) * 257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 = (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001 : Int) * 257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 := rfl
  have hBridge19 : (q11EdgeS000G038082P07LogP3 * (q11EdgeS000G038082P07LogY ^ 2)) = q11EdgeS000G038082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 3 q11EdgeS000G038082P07LogP3 q11EdgeS000G038082P07LogP4 q11EdgeS000G038082P07LogP3_exact hBridge19
theorem q11EdgeS000G038082P07LogP5_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P07LogP5 := by
  have hBridge1 : q11EdgeS000G038082P07LogP5 = N3.frac (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001) (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049) := rfl
  have hBridge2 : q11EdgeS000G038082P07LogP4 = N3.frac (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001) (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361) := rfl
  have hBridge3 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt4 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge8 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge10 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge9.trans hBridge8
  have hInt11 : (257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2309919224382305546131622472545917989687331831029490818492138144021757297566343357602420001 : Int) * (38985148991602863105001 : Int) * (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 : Int) = (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001 : Int) * 257618985262556426741940363244782665106641717494952223730403731874091742423292354340565250923779361 * 4006309218141449617400809 := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogP4 * (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001) (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001 : Int) * 1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 = (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001 : Int) * 1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 := rfl
  have hBridge19 : (q11EdgeS000G038082P07LogP4 * (q11EdgeS000G038082P07LogY ^ 2)) = q11EdgeS000G038082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 4 q11EdgeS000G038082P07LogP4 q11EdgeS000G038082P07LogP5 q11EdgeS000G038082P07LogP4_exact hBridge19
theorem q11EdgeS000G038082P07LogP6_exact : (q11EdgeS000G038082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P07LogP6 := by
  have hBridge1 : q11EdgeS000G038082P07LogP6 = N3.frac (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001) (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641) := rfl
  have hBridge2 : q11EdgeS000G038082P07LogP5 = N3.frac (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001) (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049) := rfl
  have hBridge3 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hInt4 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge8 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge10 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge9.trans hBridge8
  have hInt11 : (1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90052545121111906735939544136590432884860773934752345238592005020078615501677803433304812738501255611674565525001 : Int) * (38985148991602863105001 : Int) * (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 : Int) = (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001 : Int) * 1032101315425626069601950643341477182687171426102730792715325969496172388018238175660889068695858896930014802463463818903049 * 4006309218141449617400809 := rfl
  have hBridge15 : (q11EdgeS000G038082P07LogP5 * (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001) (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001 : Int) * 4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 = (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001 : Int) * 4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 := rfl
  have hBridge19 : (q11EdgeS000G038082P07LogP5 * (q11EdgeS000G038082P07LogY ^ 2)) = q11EdgeS000G038082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07LogY ^ 2) 5 q11EdgeS000G038082P07LogP5 q11EdgeS000G038082P07LogP6 q11EdgeS000G038082P07LogP5_exact hBridge19
def q11EdgeS000G038082P07LogPositive : QI := ⟨((136122957883 : Rat) / 274877906944), ((272245915767 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P07LogPositive_exact : logPos q11EdgeS000G038082P07LogArgument q11EdgeS000G038082P07LogK = q11EdgeS000G038082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P07LogArgument q11EdgeS000G038082P07LogK q11EdgeS000G038082P07LogDown q11EdgeS000G038082P07LogUp q11EdgeS000G038082P07LogY q11EdgeS000G038082P07LogH0 q11EdgeS000G038082P07LogP6 q11EdgeS000G038082P07LogPositive
    q11EdgeS000G038082P07LogDown_exact q11EdgeS000G038082P07LogUp_exact q11EdgeS000G038082P07LogY_exact q11EdgeS000G038082P07LogH0_exact q11EdgeS000G038082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07LogDown = N3.frac (902065055277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P07LogUp = N3.frac (451032527639) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082P07LogY = N3.frac (-197446572499) (2001576683053) := rfl
  have hBridge7 : q11EdgeS000G038082P07LogH0 = N3.frac (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092) (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435) := rfl
  have hBridge8 : q11EdgeS000G038082P07LogP6 = N3.frac (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001) (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902065055277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902065055276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001576683053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001576683052 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197446572499 : Int) * 1 < (0 : Int) * 2001576683053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197446572498 rfl
  have hBridge16 : q11EdgeS000G038082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082P07LogY) = N3.frac (197446572499) (2001576683053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197446572499) (2001576683053))
  have hInt18 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197446572499 : Int) * (326172662551357764998240909732685472079180182430667657505919630062335977243311494682268059059317789242309036144440999616965092 : Int) * (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) = (-64401674263638523257611778391002396772845890158780867678717061758770280420067517197622493292807603615111973383256181266699129267930204908 : Int) * 2001576683053 * 325111914359072211924614452652565312546458999222360199705327680391294302225745025333180056639195552532954662775991102954460435 := rfl
  have hBridge22 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0) = N3.frac (-64401674263638523257611778391002396772845890158780867678717061758770280420067517197622493292807603615111973383256181266699129267930204908) (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64401674263638523257611778391002396772845890158780867678717061758770280420067517197622493292807603615111973383256181266699129267930204908 : Int) * (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) = (-128803348527277046515223556782004793545691780317561735357434123517540560840135034395244986585615207230223946766512362533398258535860409816 : Int) * 1 * 650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) = N3.frac (-128803348527277046515223556782004793545691780317561735357434123517540560840135034395244986585615207230223946766512362533398258535860409816) (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8276353481672810367600758366231233047264862273686633544467027131172623783614571711901875090782892408103686472849677634201467861316588126107044557267741125634973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197446572499 : Int) * (3510711888619587180649655800226018521338688612164287355913071485799689066185730150815462148030709649684117500814547424501530732553630001 : Int) * (8276353481672810367600758366231233047264862273686633544467027131172623783614571711901875090782892408103686472849677634201467861316588126107044557267741125634973 : Int) = (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * 2001576683053 * 4134917014045601652253230948864831379020928677853969746979095246875800928547364709028669655622868242793011421177535784113177773643454110972945166641 := rfl
  have hBridge32 : ((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) = N3.frac (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499) (8276353481672810367600758366231233047264862273686633544467027131172623783614571711901875090782892408103686472849677634201467861316588126107044557267741125634973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001576683053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197446572499 : Int) * (-197446572499 : Int) * (4006309218141449617400809 : Int) = (38985148991602863105001 : Int) * 2001576683053 * 2001576683053 := rfl
  have hBridge37 : (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) = N3.frac (38985148991602863105001) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082P07LogY ^ 2) = (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogY) := pow_two q11EdgeS000G038082P07LogY
  have hBridge39 : (q11EdgeS000G038082P07LogY ^ 2) = N3.frac (38985148991602863105001) (4006309218141449617400809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4006309218141449617400809 - (38985148991602863105001 : Int) * 1) * (4006309218141449617400809 : Int) = (3967324069149846754295808 : Int) * 1 * 4006309218141449617400809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2)) = N3.frac (3967324069149846754295808) (4006309218141449617400809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8276353481672810367600758366231233047264862273686633544467027131172623783614571711901875090782892408103686472849677634201467861316588126107044557267741125634973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4006309218141449617400809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8195816794157744543588539651915472445236379018215367198814406889338420777286369164071287609059646316758190427662998515389557422007474363961670645063795003621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3967324069149846754295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * 4006309218141449617400809 * (8195816794157744543588539651915472445236379018215367198814406889338420777286369164071287609059646316758190427662998515389557422007474363961670645063795003621376 : Int) = (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * 8276353481672810367600758366231233047264862273686633544467027131172623783614571711901875090782892408103686472849677634201467861316588126107044557267741125634973 * (3967324069149846754295808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))) = N3.frac (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499) (8195816794157744543588539651915472445236379018215367198814406889338420777286369164071287609059646316758190427662998515389557422007474363961670645063795003621376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8195816794157744543588539651915472445236379018215367198814406889338420777286369164071287609059646316758190427662998515389557422007474363961670645063795003621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * (4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 : Int) = (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * 1 * 8195816794157744543588539651915472445236379018215367198814406889338420777286369164071287609059646316758190427662998515389557422007474363961670645063795003621376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2)))) = N3.frac (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499) (4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G038082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G038082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G038082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451032527639 : Int) * 1099511627776 - (902065055277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G038082P07LogUp - q11EdgeS000G038082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902065055277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902065055277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902065055277 : Int) = (1 : Int) * 1099511627776 * (902065055277 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082P07LogUp - q11EdgeS000G038082P07LogDown) / q11EdgeS000G038082P07LogDown) = N3.frac (1) (902065055277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128803348527277046515223556782004793545691780317561735357434123517540560840135034395244986585615207230223946766512362533398258535860409816 : Int) * 4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 - (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * 650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055) * (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) = (-85167437466633232591478339752197009568905966707981505365288908857814293340869747298918934742899971269504190116434313170049122848044123106814372218468986029104283 : Int) * 650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 * 4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) = N3.frac (-85167437466633232591478339752197009568905966707981505365288908857814293340869747298918934742899971269504190116434313170049122848044123106814372218468986029104283) (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-85167437466633232591478339752197009568905966707981505365288908857814293340869747298918934742899971269504190116434313170049122848044123106814372218468986029104283 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240) * (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 : Int) = (20320911021644783679308148106033684689844503751055625669743144817570273324260082531234195972166408082803181815427932817487250856753368888786562705264481630618527131476619342933 : Int) * 430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogK : Rat) * L2.lo)) = N3.frac (20320911021644783679308148106033684689844503751055625669743144817570273324260082531234195972166408082803181815427932817487250856753368888786562705264481630618527131476619342933) (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128803348527277046515223556782004793545691780317561735357434123517540560840135034395244986585615207230223946766512362533398258535860409816 : Int) * 4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 + (693178029439428533295593273878722426559616159595281656717959285462717956198298377622235350981335782924773998573414229605715216721626885398067942499 : Int) * 650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055) * (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) = (-85167437466487665205296059760204934981391434998403985971773899709903521890922576528117292083599301845798109602020110630348705859826922911302830572535391761179493 : Int) * 650736427163842760362573669426186795718185648623953634916192446530073358586544843028101993952291704829141006392798441016227945998623508055 * 4097908397078872271794269825957736222618189509107683599407203444669210388643184582035643804529823158379095213831499257694778711003737181980835322531897501810688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) = N3.frac (-85167437466487665205296059760204934981391434998403985971773899709903521890922576528117292083599301845798109602020110630348705859826922911302830572535391761179493) (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902065055277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-85167437466487665205296059760204934981391434998403985971773899709903521890922576528117292083599301845798109602020110630348705859826922911302830572535391761179493 : Int) * 902065055277 + (1 : Int) * 430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240) * (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) = (-85167437466010670359773356282539890669911765686643492712117975952815885366773005327159836572313003960276619228645263331749521435876504302945225533070770096022373 : Int) * 430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 * 902065055277 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogUp - q11EdgeS000G038082P07LogDown) / q11EdgeS000G038082P07LogDown)) = N3.frac (-85167437466010670359773356282539890669911765686643492712117975952815885366773005327159836572313003960276619228645263331749521435876504302945225533070770096022373) (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-85167437466010670359773356282539890669911765686643492712117975952815885366773005327159836572313003960276619228645263331749521435876504302945225533070770096022373 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240) * (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 : Int) = (20320911021704155840423342794005791669932985592435132253581211186002767940962591298691143800592244807117043041248920640013172335942280920525520916214723514582102276136219528107 : Int) * 430280381693281588538398331725562303374909898456306777937756361690267090807534381113742599475631431629804997452307422057951764655392404107987708865849237690122240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogUp - q11EdgeS000G038082P07LogDown) / q11EdgeS000G038082P07LogDown)) + ((q11EdgeS000G038082P07LogK : Rat) * L2.hi)) = N3.frac (20320911021704155840423342794005791669932985592435132253581211186002767940962591298691143800592244807117043041248920640013172335942280920525520916214723514582102276136219528107) (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544491831532 : Int) * 41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 ≤ (20320911021644783679308148106033684689844503751055625669743144817570273324260082531234195972166408082803181815427932817487250856753368888786562705264481630618527131476619342933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9794612964743290636957762590252067923800322332935271342001456035261598231480519944199197362699453523964872201767574924542831429398408875824141339443546465477700233790392107008 rfl
  have hInt115 : (20320911021644783679308148106033684689844503751055625669743144817570273324260082531234195972166408082803181815427932817487250856753368888786562705264481630618527131476619342933 : Int) * 1099511627776 < ((544491831532 : Int)+1) * 41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31240121922692773943806848818512037241195815138865225516381375699421161130505104475370066045544816002498159324064355432241203743578314233229251916348044958522299766209607892991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogK : Rat) * L2.lo))) = N3.frac (544491831532) 1099511627776 := root129_rdn_cert (544491831532 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544491831534 : Int)-1) * 41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 < (20320911021704155840423342794005791669932985592435132253581211186002767940962591298691143800592244807117043041248920640013172335942280920525520916214723514582102276136219528107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34040259589653868875552905342986252682603302224636140831151721883511451318995058357830034399588497119706883405685370105121172484195004203111989661375373038649373259806153900031 rfl
  have hInt119 : (20320911021704155840423342794005791669932985592435132253581211186002767940962591298691143800592244807117043041248920640013172335942280920525520916214723514582102276136219528107 : Int) * 1099511627776 ≤ (544491831534 : Int) * 41034734887436064580764611408764105164996137471800496858382831734682759361985624419569263408244269526463031525831930356784035172976723109053393255791591424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6994475297782195705211706065777852482392835247164356027231109851171308042990566061739229008655772406756148120146560251662862688781718905941403594416218385350626740193846099968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogUp - q11EdgeS000G038082P07LogDown) / q11EdgeS000G038082P07LogDown)) + ((q11EdgeS000G038082P07LogK : Rat) * L2.hi))) = N3.frac (544491831534) 1099511627776 := root129_rup_cert (544491831534 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082P07LogPositive.lo = N3.frac (136122957883) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G038082P07LogPositive.hi = N3.frac (272245915767) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544491831532 : Int) * 274877906944 = (136122957883 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogK : Rat) * L2.lo))) = q11EdgeS000G038082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544491831534 : Int) * 549755813888 = (272245915767 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082P07LogY * q11EdgeS000G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P07LogY) * q11EdgeS000G038082P07LogP6) / ((1 : Rat) - (q11EdgeS000G038082P07LogY ^ 2))))) + ((q11EdgeS000G038082P07LogUp - q11EdgeS000G038082P07LogDown) / q11EdgeS000G038082P07LogDown)) + ((q11EdgeS000G038082P07LogK : Rat) * L2.hi))) = q11EdgeS000G038082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082P07LogValue : QI := ⟨((136122957883 : Rat) / 274877906944), ((272245915767 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P07LogValue_exact : logI q11EdgeS000G038082P07LogArgument = q11EdgeS000G038082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P07LogArgument q11EdgeS000G038082P07LogK q11EdgeS000G038082P07LogPositive q11EdgeS000G038082P07LogValue q11EdgeS000G038082P07LogK_exact q11EdgeS000G038082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07LogArgument = N3.frac (2508104289166629950727655847176612314329) (1528542655255930928218228613981906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1528542655255930928218228613981906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1528542655255930928218228613981906640624 rfl
  have hInt7 : (0 : Int) * 1528542655255930928218228613981906640625 < (2508104289166629950727655847176612314329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508104289166629950727655847176612314328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P07LogPositive.lo = N3.frac (136122957883) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G038082P07LogPositive.hi = N3.frac (272245915767) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G038082P07LogValue.lo = N3.frac (136122957883) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G038082P07LogValue.hi = N3.frac (272245915767) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136122957883 : Int) * 274877906944 = (136122957883 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G038082P07LogPositive.lo = q11EdgeS000G038082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272245915767 : Int) * 549755813888 = (272245915767 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G038082P07LogPositive.hi = q11EdgeS000G038082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P07AtanMagnitude : Rat := ((50011227256050135323 : Rat) / 2642241001562500000)
def q11EdgeS000G038082P07AtanReduced : Rat := ((2642241001562500000 : Rat) / 50011227256050135323)
def q11EdgeS000G038082P07AtanRatio : Rat := ((2642241001562500000 : Rat) / 50011227256050135323)
def q11EdgeS000G038082P07AtanDown : Rat := ((14522612541 : Rat) / 274877906944)
def q11EdgeS000G038082P07AtanUp : Rat := ((58090450165 : Rat) / 1099511627776)
def q11EdgeS000G038082P07AtanIndex : Nat := 0
theorem q11EdgeS000G038082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P07AtanArgument = q11EdgeS000G038082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P07AtanArgument = N3.frac (50011227256050135323) (2642241001562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2642241001562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642241001562499999 rfl
  have hInt5 : (0 : Int) * 2642241001562500000 ≤ (50011227256050135323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50011227256050135323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P07AtanMagnitude = N3.frac (50011227256050135323) (2642241001562500000) := rfl
  have hInt8 : (2642241001562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2642241001562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50011227256050135323 : Int) * 2642241001562500000 = (50011227256050135323 : Int) * 2642241001562500000 := rfl
  have hBridge11 : q11EdgeS000G038082P07AtanArgument = q11EdgeS000G038082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P07AtanMagnitude = q11EdgeS000G038082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P07AtanMagnitude = N3.frac (50011227256050135323) (2642241001562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2642241001562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642241001562499999 rfl
  have hInt5 : (1 : Int) * 2642241001562500000 < (50011227256050135323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47368986254487635322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2642241001562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2642241001562500000 * (50011227256050135323 : Int) = (2642241001562500000 : Int) * 1 * (50011227256050135323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P07AtanMagnitude) = N3.frac (2642241001562500000) (50011227256050135323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P07AtanReduced = N3.frac (2642241001562500000) (50011227256050135323) := rfl
  have hInt14 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2642241001562500000 : Int) * 50011227256050135323 = (2642241001562500000 : Int) * 50011227256050135323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P07AtanMagnitude) = q11EdgeS000G038082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P07AtanIndex_exact : atIdx q11EdgeS000G038082P07AtanReduced = q11EdgeS000G038082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P07AtanReduced = N3.frac (2642241001562500000) (50011227256050135323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50011227256050135323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50011227256050135322 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2642241001562500000 : Int) * 8 < (1 : Int) * 50011227256050135323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28873299243550135322 rfl
  have hBridge13 : q11EdgeS000G038082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P07AtanIndex]
theorem q11EdgeS000G038082P07AtanRatio_exact : (q11EdgeS000G038082P07AtanReduced - (q11EdgeS000G038082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P07AtanReduced * ((q11EdgeS000G038082P07AtanIndex : Rat) / 4)) = q11EdgeS000G038082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P07AtanReduced = N3.frac (2642241001562500000) (50011227256050135323) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2642241001562500000 : Int) * 1 - (0 : Int) * 50011227256050135323) * (50011227256050135323 : Int) = (2642241001562500000 : Int) * 50011227256050135323 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P07AtanReduced - ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2642241001562500000) (50011227256050135323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2642241001562500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50011227256050135323 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P07AtanReduced * ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P07AtanReduced * ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2642241001562500000 : Int) * 1 * (50011227256050135323 : Int) = (2642241001562500000 : Int) * 50011227256050135323 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P07AtanReduced - ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P07AtanReduced * ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2642241001562500000) (50011227256050135323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P07AtanRatio = N3.frac (2642241001562500000) (50011227256050135323) := rfl
  have hInt35 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50011227256050135323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2642241001562500000 : Int) * 50011227256050135323 = (2642241001562500000 : Int) * 50011227256050135323 := rfl
  have hBridge38 : ((q11EdgeS000G038082P07AtanReduced - ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P07AtanReduced * ((q11EdgeS000G038082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P07AtanDown_exact : rdn q11EdgeS000G038082P07AtanRatio = q11EdgeS000G038082P07AtanDown := by
  have hBridge1 : q11EdgeS000G038082P07AtanRatio = N3.frac (2642241001562500000) (50011227256050135323) := rfl
  have hInt2 : 0 < (50011227256050135323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58090450164 : Int) * 50011227256050135323 ≤ (2642241001562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46414080933812457028 rfl
  have hInt4 : (2642241001562500000 : Int) * 1099511627776 < ((58090450164 : Int)+1) * 50011227256050135323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3597146322237678294 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P07AtanRatio) = N3.frac (58090450164) 1099511627776 := root129_rdn_cert (58090450164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58090450164 : Int) * 274877906944 = (14522612541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P07AtanRatio) = q11EdgeS000G038082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P07AtanUp_exact : rup q11EdgeS000G038082P07AtanRatio = q11EdgeS000G038082P07AtanUp := by
  have hBridge1 : q11EdgeS000G038082P07AtanRatio = N3.frac (2642241001562500000) (50011227256050135323) := rfl
  have hInt2 : 0 < (50011227256050135323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58090450165 : Int)-1) * 50011227256050135323 < (2642241001562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46414080933812457027 rfl
  have hInt4 : (2642241001562500000 : Int) * 1099511627776 ≤ (58090450165 : Int) * 50011227256050135323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3597146322237678295 rfl
  have hBridge5 : (rup q11EdgeS000G038082P07AtanRatio) = N3.frac (58090450165) 1099511627776 := root129_rup_cert (58090450165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P07AtanUp = N3.frac (58090450165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58090450165 : Int) * 1099511627776 = (58090450165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P07AtanRatio) = q11EdgeS000G038082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P07AtanH0 : Rat := ((947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G038082P07AtanH1 : Rat := ((12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G038082P07AtanH2 : Rat := ((33148574329667075834558190211049648887857049195261536761526143426196437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G038082P07AtanH3 : Rat := ((62662871702130323282998682295070540912751847735 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G038082P07AtanH4 : Rat := ((829238344509913463320367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G038082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P07AtanP1 : Rat := ((210906275016010476681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G038082P07AtanP2 : Rat := ((44481456841129044995784481913552844775761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G038082P07AtanP3 : Rat := ((9381418369647963001860100279809109698287566879418534164529241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G038082P07AtanP4 : Rat := ((1978600002709225918102085570961428932686409935307341241756257727967672230373129121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G038082P07AtanP5 : Rat := ((417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G038082P07AtanP6 : Rat := ((88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G038082P07AtanH6_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 6 0 = q11EdgeS000G038082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P07AtanH5_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 5 1 = q11EdgeS000G038082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-210906275016010476681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH6)) = q11EdgeS000G038082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P07AtanDown ^ 2) 5 0 q11EdgeS000G038082P07AtanH6 q11EdgeS000G038082P07AtanH5 q11EdgeS000G038082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4054562a8083215a : q11EdgeS000G038082P07AtanH4 = N3.frac (829238344509913463320367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanH4_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 4 2 = q11EdgeS000G038082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH4 = N3.frac (829238344509913463320367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4054562a8083215a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-210906275016010476681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-210906275016010476681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH5) = N3.frac (-210906275016010476681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-210906275016010476681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829238344509913463320367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH5)) = N3.frac (829238344509913463320367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829238344509913463320367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829238344509913463320367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH5)) = q11EdgeS000G038082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P07AtanDown ^ 2) 4 1 q11EdgeS000G038082P07AtanH5 q11EdgeS000G038082P07AtanH4 q11EdgeS000G038082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d626189b5e5dbdd : q11EdgeS000G038082P07AtanH3 = N3.frac (62662871702130323282998682295070540912751847735) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanH3_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 3 3 = q11EdgeS000G038082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH3 = N3.frac (62662871702130323282998682295070540912751847735) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2d626189b5e5dbdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P07AtanH4 = N3.frac (829238344509913463320367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4054562a8083215a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-210906275016010476681 : Int) * (829238344509913463320367 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-19432396704558783366557194386749298298429103 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH4) = N3.frac (-19432396704558783366557194386749298298429103) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-19432396704558783366557194386749298298429103 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62662871702130323282998682295070540912751847735 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH4)) = N3.frac (62662871702130323282998682295070540912751847735) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62662871702130323282998682295070540912751847735 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62662871702130323282998682295070540912751847735 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH4)) = q11EdgeS000G038082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P07AtanDown ^ 2) 3 2 q11EdgeS000G038082P07AtanH4 q11EdgeS000G038082P07AtanH3 q11EdgeS000G038082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_191626a5f566095e : q11EdgeS000G038082P07AtanH2 = N3.frac (33148574329667075834558190211049648887857049195261536761526143426196437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanH2_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 2 4 = q11EdgeS000G038082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH2 = N3.frac (33148574329667075834558190211049648887857049195261536761526143426196437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_191626a5f566095e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P07AtanH3 = N3.frac (62662871702130323282998682295070540912751847735) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2d626189b5e5dbdd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-210906275016010476681 : Int) * (62662871702130323282998682295070540912751847735 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-13215992852502478494314475231707220412782546661689707038700880167535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH3) = N3.frac (-13215992852502478494314475231707220412782546661689707038700880167535) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-13215992852502478494314475231707220412782546661689707038700880167535 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33148574329667075834558190211049648887857049195261536761526143426196437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH3)) = N3.frac (33148574329667075834558190211049648887857049195261536761526143426196437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33148574329667075834558190211049648887857049195261536761526143426196437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33148574329667075834558190211049648887857049195261536761526143426196437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH3)) = q11EdgeS000G038082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P07AtanDown ^ 2) 2 3 q11EdgeS000G038082P07AtanH3 q11EdgeS000G038082P07AtanH2 q11EdgeS000G038082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d21654e3528bc730 : q11EdgeS000G038082P07AtanH1 = N3.frac (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanH1_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 1 5 = q11EdgeS000G038082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH1 = N3.frac (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d21654e3528bc730
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P07AtanH2 = N3.frac (33148574329667075834558190211049648887857049195261536761526143426196437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_191626a5f566095e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-210906275016010476681 : Int) * (33148574329667075834558190211049648887857049195261536761526143426196437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-6991242333961429430722714092296597805307395850316631239351246875151466523239154499113785597 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH2) = N3.frac (-6991242333961429430722714092296597805307395850316631239351246875151466523239154499113785597) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-6991242333961429430722714092296597805307395850316631239351246875151466523239154499113785597 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH2)) = N3.frac (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH2)) = q11EdgeS000G038082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P07AtanDown ^ 2) 1 4 q11EdgeS000G038082P07AtanH2 q11EdgeS000G038082P07AtanH1 q11EdgeS000G038082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e99567fba157e9f0 : q11EdgeS000G038082P07AtanH0 = N3.frac (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanH0_exact : hsum (-q11EdgeS000G038082P07AtanDown ^ 2) 0 6 = q11EdgeS000G038082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge8 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (-210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P07AtanH0 = N3.frac (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e99567fba157e9f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P07AtanH1 = N3.frac (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d21654e3528bc730
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-210906275016010476681 : Int) * (12527167887218550003121457298324879678661123117431217410200571427397534406972436646592386479369 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-880686105197816807132289854712290894045060736823713439224484017863768128776704583315339678821365794105025687364763 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH1) = N3.frac (-880686105197816807132289854712290894045060736823713439224484017863768128776704583315339678821365794105025687364763) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-880686105197816807132289854712290894045060736823713439224484017863768128776704583315339678821365794105025687364763 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH1)) = N3.frac (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P07AtanDown ^ 2)) * q11EdgeS000G038082P07AtanH1)) = q11EdgeS000G038082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P07AtanDown ^ 2) 0 5 q11EdgeS000G038082P07AtanH1 q11EdgeS000G038082P07AtanH0 q11EdgeS000G038082P07AtanH1_exact hBridge33
theorem q11EdgeS000G038082P07AtanP0_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_faeb33cd5e2106cb : q11EdgeS000G038082P07AtanP1 = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanP1_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP1 = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_faeb33cd5e2106cb
  have hBridge2 : q11EdgeS000G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge10 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (210906275016010476681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07AtanP0 * (q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210906275016010476681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (210906275016010476681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P07AtanP0 * (q11EdgeS000G038082P07AtanDown ^ 2)) = q11EdgeS000G038082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07AtanDown ^ 2) 0 q11EdgeS000G038082P07AtanP0 q11EdgeS000G038082P07AtanP1 q11EdgeS000G038082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a51d564d61067fa : q11EdgeS000G038082P07AtanP2 = N3.frac (44481456841129044995784481913552844775761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanP2_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP2 = N3.frac (44481456841129044995784481913552844775761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4a51d564d61067fa
  have hBridge2 : q11EdgeS000G038082P07AtanP1 = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_faeb33cd5e2106cb
  have hBridge3 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge10 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210906275016010476681 : Int) * (210906275016010476681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (44481456841129044995784481913552844775761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07AtanP1 * (q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (44481456841129044995784481913552844775761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44481456841129044995784481913552844775761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (44481456841129044995784481913552844775761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P07AtanP1 * (q11EdgeS000G038082P07AtanDown ^ 2)) = q11EdgeS000G038082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07AtanDown ^ 2) 1 q11EdgeS000G038082P07AtanP1 q11EdgeS000G038082P07AtanP2 q11EdgeS000G038082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b5d0197c4e0123a : q11EdgeS000G038082P07AtanP3 = N3.frac (9381418369647963001860100279809109698287566879418534164529241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanP3_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP3 = N3.frac (9381418369647963001860100279809109698287566879418534164529241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b5d0197c4e0123a
  have hBridge2 : q11EdgeS000G038082P07AtanP2 = N3.frac (44481456841129044995784481913552844775761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4a51d564d61067fa
  have hBridge3 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge10 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44481456841129044995784481913552844775761 : Int) * (210906275016010476681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (9381418369647963001860100279809109698287566879418534164529241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07AtanP2 * (q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (9381418369647963001860100279809109698287566879418534164529241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9381418369647963001860100279809109698287566879418534164529241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (9381418369647963001860100279809109698287566879418534164529241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P07AtanP2 * (q11EdgeS000G038082P07AtanDown ^ 2)) = q11EdgeS000G038082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07AtanDown ^ 2) 2 q11EdgeS000G038082P07AtanP2 q11EdgeS000G038082P07AtanP3 q11EdgeS000G038082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fe8779126989d23 : q11EdgeS000G038082P07AtanP4 = N3.frac (1978600002709225918102085570961428932686409935307341241756257727967672230373129121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanP4_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP4 = N3.frac (1978600002709225918102085570961428932686409935307341241756257727967672230373129121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4fe8779126989d23
  have hBridge2 : q11EdgeS000G038082P07AtanP3 = N3.frac (9381418369647963001860100279809109698287566879418534164529241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b5d0197c4e0123a
  have hBridge3 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge10 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9381418369647963001860100279809109698287566879418534164529241 : Int) * (210906275016010476681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1978600002709225918102085570961428932686409935307341241756257727967672230373129121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07AtanP3 * (q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (1978600002709225918102085570961428932686409935307341241756257727967672230373129121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1978600002709225918102085570961428932686409935307341241756257727967672230373129121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1978600002709225918102085570961428932686409935307341241756257727967672230373129121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P07AtanP3 * (q11EdgeS000G038082P07AtanDown ^ 2)) = q11EdgeS000G038082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07AtanDown ^ 2) 3 q11EdgeS000G038082P07AtanP3 q11EdgeS000G038082P07AtanP4 q11EdgeS000G038082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f55b29de4a9813b7 : q11EdgeS000G038082P07AtanP5 = N3.frac (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanP5_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP5 = N3.frac (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f55b29de4a9813b7
  have hBridge2 : q11EdgeS000G038082P07AtanP4 = N3.frac (1978600002709225918102085570961428932686409935307341241756257727967672230373129121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4fe8779126989d23
  have hBridge3 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge10 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1978600002709225918102085570961428932686409935307341241756257727967672230373129121 : Int) * (210906275016010476681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07AtanP4 * (q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P07AtanP4 * (q11EdgeS000G038082P07AtanDown ^ 2)) = q11EdgeS000G038082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07AtanDown ^ 2) 4 q11EdgeS000G038082P07AtanP4 q11EdgeS000G038082P07AtanP5 q11EdgeS000G038082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92923fcedd319388 : q11EdgeS000G038082P07AtanP6 = N3.frac (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanP6_exact : (q11EdgeS000G038082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P07AtanP6 = N3.frac (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_92923fcedd319388
  have hBridge2 : q11EdgeS000G038082P07AtanP5 = N3.frac (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f55b29de4a9813b7
  have hBridge3 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14522612541 : Int) * (14522612541 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (210906275016010476681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P07AtanDown ^ 2) = (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanDown) := pow_two q11EdgeS000G038082P07AtanDown
  have hBridge10 : (q11EdgeS000G038082P07AtanDown ^ 2) = N3.frac (210906275016010476681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (417299156318071075724768535888057401681460991255876806407531680864873218368390980770374518720772527401 : Int) * (210906275016010476681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P07AtanP5 * (q11EdgeS000G038082P07AtanDown ^ 2)) = N3.frac (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P07AtanP5 * (q11EdgeS000G038082P07AtanDown ^ 2)) = q11EdgeS000G038082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P07AtanDown ^ 2) 5 q11EdgeS000G038082P07AtanP5 q11EdgeS000G038082P07AtanP6 q11EdgeS000G038082P07AtanP5_exact hBridge19
def q11EdgeS000G038082P07AtanSeries : QI := ⟨((13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Rat) / (5005 * 2 ^ 494)), ((13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G038082P07AtanShifted : QI := ⟨((13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Rat) / (5005 * 2 ^ 494)), ((13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G038082P07AtanPositive : QI := ⟨((7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G038082P07AtanValue : QI := ⟨((1669072335375 : Rat) / 1099511627776), ((1669072335377 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00829460bc6b81b2 : q11EdgeS000G038082P07AtanSeries.lo = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0d348af77ed714c : q11EdgeS000G038082P07AtanSeries.hi = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanSeries_exact : atser q11EdgeS000G038082P07AtanRatio = q11EdgeS000G038082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P07AtanRatio q11EdgeS000G038082P07AtanDown q11EdgeS000G038082P07AtanUp q11EdgeS000G038082P07AtanH0 q11EdgeS000G038082P07AtanP6 q11EdgeS000G038082P07AtanSeries
    q11EdgeS000G038082P07AtanDown_exact q11EdgeS000G038082P07AtanUp_exact q11EdgeS000G038082P07AtanH0_exact q11EdgeS000G038082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07AtanDown = N3.frac (14522612541) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G038082P07AtanUp = N3.frac (58090450165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P07AtanH0 = N3.frac (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e99567fba157e9f0
  have hBridge7 : q11EdgeS000G038082P07AtanP6 = N3.frac (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_92923fcedd319388
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14522612541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14522612541 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14522612541 : Int) * (947230087995544339238332112554993416290686165458751097008281326021798911997874925753840442079346916812804460329392997 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (13756255555136625773144160325714170939595552607986459699609973966140286518760493762102167083054507651195317804960379729149775377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanH0) = N3.frac (13756255555136625773144160325714170939595552607986459699609973966140286518760493762102167083054507651195317804960379729149775377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14522612541 : Int) * (88011010626368244177585307918145995392773928879595030488821999268895726192594706072584864763430699524095867775259144036081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) = N3.frac (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) / (13 : Rat)) = N3.frac (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13756255555136625773144160325714170939595552607986459699609973966140286518760493762102167083054507651195317804960379729149775377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanH0) - ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) / (13 : Rat))) = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13756255555136625773144160325714170939595552607986459699609973966140286518760493762102167083054507651195317804960379729149775377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1278149806668579728177550623869413634160026880324648868778243726899157904425878059739929813300187675093037381039256214703315287091821 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13512112673980246279071670040890216069378601429667271123790377998595556826315116757871239790263208287423127788010541099497168160834685818977670834736621 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanH0) + ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) / (13 : Rat))) = N3.frac (13512112673980246279071670040890216069378601429667271123790377998595556826315116757871239790263208287423127788010541099497168160834685818977670834736621) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58090450165 : Int) * 274877906944 - (14522612541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G038082P07AtanUp - q11EdgeS000G038082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((13512112673980246279071670040890216069378601429667271123790377998595556826315116757871239790263208287423127788010541099497168160834685818977670834736621 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanH0) + ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P07AtanUp - q11EdgeS000G038082P07AtanDown)) = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P07AtanSeries.lo = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00829460bc6b81b2
  have hBridge52 : q11EdgeS000G038082P07AtanSeries.hi = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0d348af77ed714c
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanH0) - ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) / (13 : Rat))) = q11EdgeS000G038082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanH0) + ((q11EdgeS000G038082P07AtanDown * q11EdgeS000G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P07AtanUp - q11EdgeS000G038082P07AtanDown)) = q11EdgeS000G038082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57dc7dd8d5e39b44 : q11EdgeS000G038082P07AtanShifted.lo = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c160ff4d1f75e81a : q11EdgeS000G038082P07AtanShifted.hi = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanShifted_exact : atanS q11EdgeS000G038082P07AtanReduced = q11EdgeS000G038082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P07AtanReduced q11EdgeS000G038082P07AtanRatio q11EdgeS000G038082P07AtanIndex q11EdgeS000G038082P07AtanSeries q11EdgeS000G038082P07AtanShifted
    q11EdgeS000G038082P07AtanIndex_exact q11EdgeS000G038082P07AtanRatio_exact q11EdgeS000G038082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07AtanSeries.lo = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00829460bc6b81b2
  have hBridge5 : q11EdgeS000G038082P07AtanSeries.hi = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0d348af77ed714c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P07AtanSeries.lo) = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P07AtanSeries.hi) = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P07AtanShifted.lo = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57dc7dd8d5e39b44
  have hBridge17 : q11EdgeS000G038082P07AtanShifted.hi = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c160ff4d1f75e81a
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P07AtanSeries.lo) = q11EdgeS000G038082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P07AtanSeries.hi) = q11EdgeS000G038082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54b5ca16e1faae9c : q11EdgeS000G038082P07AtanPositive.lo = N3.frac (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3632da45fd2c4634 : q11EdgeS000G038082P07AtanPositive.hi = N3.frac (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P07AtanPositive_exact : atanP q11EdgeS000G038082P07AtanMagnitude = q11EdgeS000G038082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P07AtanMagnitude q11EdgeS000G038082P07AtanReduced q11EdgeS000G038082P07AtanShifted q11EdgeS000G038082P07AtanPositive
    q11EdgeS000G038082P07AtanReduced_exact q11EdgeS000G038082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07AtanMagnitude = N3.frac (50011227256050135323) (2642241001562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2642241001562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642241001562499999 rfl
  have hInt7 : (1 : Int) * 2642241001562500000 < (50011227256050135323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47368986254487635322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P07AtanShifted.lo = N3.frac (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57dc7dd8d5e39b44
  have hBridge24 : q11EdgeS000G038082P07AtanShifted.hi = N3.frac (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c160ff4d1f75e81a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13512112674213067259238038840070975471521287042111429524445739719664923766916659134639723413063053804787760533330964550418087342950355622571348681346541 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P07AtanShifted.hi) = N3.frac (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13512112673980245294896318906083825372664621050218772820569680148615927867067447045519653382337102287677171546866031277858384760607400497424899774034451 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P07AtanShifted.lo) = N3.frac (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P07AtanPositive.lo = N3.frac (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54b5ca16e1faae9c
  have hBridge46 : q11EdgeS000G038082P07AtanPositive.hi = N3.frac (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3632da45fd2c4634
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P07AtanShifted.hi) = q11EdgeS000G038082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P07AtanShifted.lo) = q11EdgeS000G038082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P07AtanValue_exact : atanI q11EdgeS000G038082P07AtanArgument = q11EdgeS000G038082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P07AtanArgument q11EdgeS000G038082P07AtanMagnitude q11EdgeS000G038082P07AtanPositive q11EdgeS000G038082P07AtanValue
    q11EdgeS000G038082P07AtanMagnitude_exact q11EdgeS000G038082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07AtanArgument = N3.frac (50011227256050135323) (2642241001562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2642241001562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642241001562499999 rfl
  have hInt7 : (0 : Int) * 2642241001562500000 ≤ (50011227256050135323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50011227256050135323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P07AtanPositive.lo = N3.frac (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54b5ca16e1faae9c
  have hBridge10 : q11EdgeS000G038082P07AtanPositive.hi = N3.frac (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3632da45fd2c4634
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1669072335375 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3111919196636381803359455551520754656136383388260286855806101858345280625479828163615643929539654858346685014939939066226071748123946705246319973165709442032894738432 rfl
  have hInt13 : (7411862508596918402725079851242340362658039291801157334539528594685898073915078271247730612459267328954703880441847621171390806471570204213921920436307517205173744007 : Int) * 1099511627776 < ((1669072335375 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1770690645342224796035823865702619518948533394251644584834548323818777359767961501603772334783088052795481794517135979896339851336940128490549505234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P07AtanPositive.lo) = N3.frac (1669072335375) 1099511627776 := root129_rdn_cert (1669072335375 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1669072335377 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3111939863131873109719453568819126509756258471432906603436861711989540961786341137373375472889323433563736291869561699849935488583531333572609204598469607343075098623 rfl
  have hInt17 : (7411862508601359129303251901878685080584990549877658435148917327521358806478564650689436027178100262211041382800466441176009541945990191053925170055622945331377622649 : Int) * 1099511627776 ≤ (1669072335377 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1770669978846733489675825848404247665328658311079024837203788470174517023461448527846040791433419477578430517587513346272476110877355500164260273801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G038082P07AtanPositive.hi) = N3.frac (1669072335377) 1099511627776 := root129_rup_cert (1669072335377 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P07AtanValue.lo = N3.frac (1669072335375) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G038082P07AtanValue.hi = N3.frac (1669072335377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669072335375 : Int) * 1099511627776 = (1669072335375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P07AtanPositive.lo) = q11EdgeS000G038082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669072335377 : Int) * 1099511627776 = (1669072335377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P07AtanPositive.hi) = q11EdgeS000G038082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P07 : EV := ⟨⟨((-118176836397 : Rat) / 137438953472), ((-945414691173 : Rat) / 1099511627776)⟩, ⟨((136122957883 : Rat) / 549755813888), ((272245915767 : Rat) / 1099511627776)⟩, ⟨((1669072335375 : Rat) / 1099511627776), ((1669072335377 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G038082P07AtU_exact : edge q11EdgeS000G038082P07U q11EdgeS000G038082Y = q11EdgeS000G038082P07 := by
  refine q11Edge082_exact q11EdgeS000G038082P07U q11EdgeS000G038082Y q11EdgeS000G038082P07LogArgument q11EdgeS000G038082P07AtanArgument q11EdgeS000G038082P07LogValue q11EdgeS000G038082P07AtanValue q11EdgeS000G038082P07
    q11EdgeS000G038082P07LogArgument_exact q11EdgeS000G038082P07AtanArgument_exact q11EdgeS000G038082P07LogValue_exact q11EdgeS000G038082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P07U = N3.frac (50011227256050135323) (39096581119785025625) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (39096581119785025625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39096581119785025624 rfl
  have hInt18 : (0 : Int) * 39096581119785025625 ≤ (50011227256050135323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50011227256050135323 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P07LogValue.lo = N3.frac (136122957883) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G038082P07LogValue.hi = N3.frac (272245915767) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136122957883 : Int) * (549755813888 : Int) = (136122957883 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) = N3.frac (136122957883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272245915767 : Int) * (1099511627776 : Int) = (272245915767 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) = N3.frac (272245915767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P07AtanValue.lo = N3.frac (1669072335375) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G038082P07AtanValue.hi = N3.frac (1669072335377) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136122957883 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413632856005 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413632856005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4298714554749126236413362176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50011227256050135323 : Int) * (-413632856005 : Int) * (4298714554749126236413362176000 : Int) = (-4137257352447023377823844632923 : Int) * 39096581119785025625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4137257352447023377823844632923) (4298714554749126236413362176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (1669072335375 : Int) * (2149357277374563118206681088 : Int) = (220504567955075044951171875 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.lo) = N3.frac (220504567955075044951171875) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4298714554749126236413362176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4298714554749126236413362176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4137257352447023377823844632923 : Int) * 2149357277374563118206681088 + (220504567955075044951171875 : Int) * 4298714554749126236413362176000) * (4298714554749126236413362176000 : Int) = (-3696248216536873287921500882923 : Int) * 4298714554749126236413362176000 * 2149357277374563118206681088 := rfl
  have hBridge57 : ((q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.lo)) = N3.frac (-3696248216536873287921500882923) (4298714554749126236413362176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272245915767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827265712009 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827265712009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39096581119785025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42987145547491262364133621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50011227256050135323 : Int) * (-827265712009 : Int) * (42987145547491262364133621760000 : Int) = (-41372573524420222550982396193907 : Int) * 39096581119785025625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41372573524420222550982396193907) (42987145547491262364133621760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (1669072335377 : Int) * (2149357277374563118206681088 : Int) = (220504567955339269051328125 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.hi) = N3.frac (220504567955339269051328125) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42987145547491262364133621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (704707304057233809248092160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41372573524420222550982396193907 : Int) * 2149357277374563118206681088 + (220504567955339269051328125 : Int) * 42987145547491262364133621760000) * (704707304057233809248092160000 : Int) = (-605942330578908806064849732687 : Int) * 42987145547491262364133621760000 * 2149357277374563118206681088 := rfl
  have hBridge77 : ((q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.hi)) = N3.frac (-605942330578908806064849732687) (704707304057233809248092160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4298714554749126236413362176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-945414691176 : Int) * 4298714554749126236413362176000 ≤ (-3696248216536873287921500882923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3327054626555412011190428106752 rfl
  have hInt80 : (-3696248216536873287921500882923 : Int) * 1099511627776 < ((-945414691176 : Int)+1) * 4298714554749126236413362176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 971659928193714225222934069247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.lo))) = N3.frac (-945414691176) 1099511627776 := root129_rdn_cert (-945414691176 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (704707304057233809248092160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-945414691173 : Int)-1) * 704707304057233809248092160000 < (-605942330578908806064849732687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132697220773043991568751525887 rfl
  have hInt84 : (-605942330578908806064849732687 : Int) * 1099511627776 ≤ (-945414691173 : Int) * 704707304057233809248092160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572010083284189817679340634112 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.hi))) = N3.frac (-945414691173) 1099511627776 := root129_rup_cert (-945414691173 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P07.g.lo = N3.frac (-118176836397) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-945414691176 : Int) * 137438953472 = (-118176836397 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.lo))) = q11EdgeS000G038082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P07.g.hi = N3.frac (-945414691173) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-945414691173 : Int) * 1099511627776 = (-945414691173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P07AtanValue.hi))) = q11EdgeS000G038082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P07.l.lo = N3.frac (136122957883) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136122957883 : Int) * 549755813888 = (136122957883 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.lo) = q11EdgeS000G038082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P07.l.hi = N3.frac (272245915767) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272245915767 : Int) * 1099511627776 = (272245915767 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P07LogValue.hi) = q11EdgeS000G038082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P07.a.lo = N3.frac (1669072335375) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669072335375 : Int) * 1099511627776 = (1669072335375 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G038082P07AtanValue.lo = q11EdgeS000G038082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P07.a.hi = N3.frac (1669072335377) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669072335377 : Int) * 1099511627776 = (1669072335377 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G038082P07AtanValue.hi = q11EdgeS000G038082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P07_exact : edge (q11EdgeS000G038082X - pinnedEdge 7) q11EdgeS000G038082Y = q11EdgeS000G038082P07 := by
  rw [q11EdgeS000G038082P07U_exact]
  exact q11EdgeS000G038082P07AtU_exact

end Li2Lean.P0.Q11Data
end
