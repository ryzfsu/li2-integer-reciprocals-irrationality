/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P00U : Rat := ((10781505226709564687199 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082P00LogArgument : Rat := ((116273271752820682131048129649267814714465601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082P00AtanArgument : Rat := ((3593835075569854895733 : Rat) / 60015552850000000000)
theorem q11EdgeS000G020082P00U_exact : q11EdgeS000G020082X - pinnedEdge 0 = q11EdgeS000G020082P00U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (8 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (10781505226709564687199 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 0) = N3.frac (10781505226709564687199) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P00U = N3.frac (10781505226709564687199) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781505226709564687199 : Int) * 5001236315068554005000 = (10781505226709564687199 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 0) = q11EdgeS000G020082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P00LogArgument_exact : q11EdgeS000G020082P00U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P00LogArgument := by
  have hBridge1 : q11EdgeS000G020082P00U = N3.frac (10781505226709564687199) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781505226709564687199 : Int) * (10781505226709564687199 : Int) * (25012364679160488783694082801601540025000000 : Int) = (116240854953565661842945629649267814714465601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082P00U * q11EdgeS000G020082P00U) = N3.frac (116240854953565661842945629649267814714465601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00U ^ 2) = (q11EdgeS000G020082P00U * q11EdgeS000G020082P00U) := pow_two q11EdgeS000G020082P00U
  have hBridge8 : (q11EdgeS000G020082P00U ^ 2) = N3.frac (116240854953565661842945629649267814714465601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116240854953565661842945629649267814714465601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (116273271752820682131048129649267814714465601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P00U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (116273271752820682131048129649267814714465601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P00LogArgument = N3.frac (116273271752820682131048129649267814714465601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116273271752820682131048129649267814714465601 : Int) * 25012364679160488783694082801601540025000000 = (116273271752820682131048129649267814714465601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P00U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P00AtanArgument_exact : q11EdgeS000G020082P00U / q11EdgeS000G020082Y = q11EdgeS000G020082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P00U = N3.frac (10781505226709564687199) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781505226709564687199 : Int) * 1000247263013710801 * (60015552850000000000 : Int) = (3593835075569854895733 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P00U / q11EdgeS000G020082Y) = N3.frac (3593835075569854895733) (60015552850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P00AtanArgument = N3.frac (3593835075569854895733) (60015552850000000000) := rfl
  have hInt10 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3593835075569854895733 : Int) * 60015552850000000000 = (3593835075569854895733 : Int) * 60015552850000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P00U / q11EdgeS000G020082Y) = q11EdgeS000G020082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P00LogK : Int := 2
def q11EdgeS000G020082P00LogDown : Rat := ((1277806156391 : Rat) / 1099511627776)
def q11EdgeS000G020082P00LogUp : Rat := ((159725769549 : Rat) / 137438953472)
def q11EdgeS000G020082P00LogY : Rat := ((178294528615 : Rat) / 2377317784167)
theorem q11EdgeS000G020082P00LogK_exact : logRed q11EdgeS000G020082P00LogArgument = q11EdgeS000G020082P00LogK := by
  have hBridge1 : q11EdgeS000G020082P00LogArgument = N3.frac (116273271752820682131048129649267814714465601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4177858362627868219435094236098146852894401 : Int) * 116273271752820682131048129649267814714465601 + (-19421324891658704062727928879385469630223632 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P00LogArgument.num = (116273271752820682131048129649267814714465601 : Int) ∧ q11EdgeS000G020082P00LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (4177858362627868219435094236098146852894401) (-19421324891658704062727928879385469630223632) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116273271752820682131048129649267814714465601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116273271752820682131048129649267814714465601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116273271752820682131048129649267814714465601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116273271752820682131048129649267814714465601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (116273271752820682131048129649267814714465601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P00LogArgument / pow2z (2 : Int)) = N3.frac (116273271752820682131048129649267814714465601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100049458716641955134776331206406160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100049458716641955134776331206406160099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116273271752820682131048129649267814714465601 : Int) * 3 ≤ (4 : Int) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51378019608105774145960935877821196256603197 rfl
  have hBridge42 : (q11EdgeS000G020082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100049458716641955134776331206406160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100049458716641955134776331206406160099999999 rfl
  have hInt45 : (2 : Int) * 100049458716641955134776331206406160100000000 ≤ (116273271752820682131048129649267814714465601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148720897825178136123591726534991123943396803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116273271752820682131048129649267814714465601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G020082P00LogDown_exact : rdn (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK) = q11EdgeS000G020082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogArgument = N3.frac (116273271752820682131048129649267814714465601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116273271752820682131048129649267814714465601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (116273271752820682131048129649267814714465601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK) = N3.frac (116273271752820682131048129649267814714465601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100049458716641955134776331206406160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277806156391 : Int) * 100049458716641955134776331206406160100000000 ≤ (116273271752820682131048129649267814714465601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72780652047395423328499409462053410368133376 rfl
  have hInt18 : (116273271752820682131048129649267814714465601 : Int) * 1099511627776 < ((1277806156391 : Int)+1) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27268806669246531806276921744352749731866623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK)) = N3.frac (1277806156391) 1099511627776 := root129_rdn_cert (1277806156391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P00LogDown = N3.frac (1277806156391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277806156391 : Int) * 1099511627776 = (1277806156391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK)) = q11EdgeS000G020082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P00LogUp_exact : rup (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK) = q11EdgeS000G020082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogArgument = N3.frac (116273271752820682131048129649267814714465601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116273271752820682131048129649267814714465601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (116273271752820682131048129649267814714465601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK) = N3.frac (116273271752820682131048129649267814714465601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100049458716641955134776331206406160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277806156392 : Int)-1) * 100049458716641955134776331206406160100000000 < (116273271752820682131048129649267814714465601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72780652047395423328499409462053410368133375 rfl
  have hInt18 : (116273271752820682131048129649267814714465601 : Int) * 1099511627776 ≤ (1277806156392 : Int) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27268806669246531806276921744352749731866624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK)) = N3.frac (1277806156392) 1099511627776 := root129_rup_cert (1277806156392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P00LogUp = N3.frac (159725769549) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277806156392 : Int) * 137438953472 = (159725769549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P00LogArgument / pow2z q11EdgeS000G020082P00LogK)) = q11EdgeS000G020082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P00LogY_exact : logCoordinate q11EdgeS000G020082P00LogDown = q11EdgeS000G020082P00LogY := by
  have hBridge1 : q11EdgeS000G020082P00LogDown = N3.frac (1277806156391) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277806156391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178294528615 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P00LogDown - (1 : Rat)) = N3.frac (178294528615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277806156391 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377317784167 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P00LogDown + (1 : Rat)) = N3.frac (2377317784167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178294528615 : Int) * 1099511627776 * (2377317784167 : Int) = (178294528615 : Int) * 1099511627776 * (2377317784167 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P00LogDown - (1 : Rat)) / (q11EdgeS000G020082P00LogDown + (1 : Rat))) = N3.frac (178294528615) (2377317784167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P00LogDown = ((q11EdgeS000G020082P00LogDown - (1 : Rat)) / (q11EdgeS000G020082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P00LogDown = N3.frac (178294528615) (2377317784167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt23 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178294528615 : Int) * 2377317784167 = (178294528615 : Int) * 2377317784167 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P00LogDown = q11EdgeS000G020082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P00LogH0 : Rat := ((63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764 : Rat) / 63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939)
def q11EdgeS000G020082P00LogH1 : Rat := ((3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497 : Rat) / 11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451)
def q11EdgeS000G020082P00LogH2 : Rat := ((1993724342488983366013335132712978032200210368697057442724192286547167425184 : Rat) / 9928556804331762055808257972967854281532931169105039629064270127667600840295)
def q11EdgeS000G020082P00LogH3 : Rat := ((352895524287820430387733992584916392714670232454231 : Rat) / 2459459537862755226792591834581175054616451271852717)
def q11EdgeS000G020082P00LogH4 : Rat := ((6939348751832227582120756 : Rat) / 62168038316083642754722779)
def q11EdgeS000G020082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P00LogP1 : Rat := ((31788938934045053818225 : Rat) / 5651639846916694795883889)
def q11EdgeS000G020082P00LogP2 : Rat := ((1010536638552445482508598152390836651342150625 : Rat) / 31941032959256561386916777072482792917096769764321)
def q11EdgeS000G020082P00LogP3 : Rat := ((32123887493558848133853036202195697208842062962000170706539320140625 : Rat) / 180519214624213855560150144963051896027871475801909811437532184139410924369)
def q11EdgeS000G020082P00LogP4 : Rat := ((1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625 : Rat) / 1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041)
def q11EdgeS000G020082P00LogP5 : Rat := ((32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625 : Rat) / 5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449)
def q11EdgeS000G020082P00LogP6 : Rat := ((1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625 : Rat) / 32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161)
theorem q11EdgeS000G020082P00LogH6_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 6 0 = q11EdgeS000G020082P00LogH6 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P00LogH5_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 5 1 = q11EdgeS000G020082P00LogH5 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31788938934045053818225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5651639846916694795883889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH6)) = q11EdgeS000G020082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 5 0 q11EdgeS000G020082P00LogH6 q11EdgeS000G020082P00LogH5 q11EdgeS000G020082P00LogH6_exact hBridge32
theorem q11EdgeS000G020082P00LogH4_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 4 2 = q11EdgeS000G020082P00LogH4 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH4 = N3.frac (6939348751832227582120756) (62168038316083642754722779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62168038316083642754722779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31788938934045053818225 : Int) * (1 : Int) * (62168038316083642754722779 : Int) = (31788938934045053818225 : Int) * 5651639846916694795883889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH5) = N3.frac (31788938934045053818225) (62168038316083642754722779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62168038316083642754722779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62168038316083642754722779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62168038316083642754722779 + (31788938934045053818225 : Int) * 9) * (62168038316083642754722779 : Int) = (6939348751832227582120756 : Int) * 9 * 62168038316083642754722779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH5)) = N3.frac (6939348751832227582120756) (62168038316083642754722779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62168038316083642754722779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62168038316083642754722779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6939348751832227582120756 : Int) * 62168038316083642754722779 = (6939348751832227582120756 : Int) * 62168038316083642754722779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH5)) = q11EdgeS000G020082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 4 1 q11EdgeS000G020082P00LogH5 q11EdgeS000G020082P00LogH4 q11EdgeS000G020082P00LogH5_exact hBridge32
theorem q11EdgeS000G020082P00LogH3_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 3 3 = q11EdgeS000G020082P00LogH3 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH3 = N3.frac (352895524287820430387733992584916392714670232454231) (2459459537862755226792591834581175054616451271852717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P00LogH4 = N3.frac (6939348751832227582120756) (62168038316083642754722779) := rfl
  have hInt19 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62168038316083642754722779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351351362551822175256084547797310722088064467407531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31788938934045053818225 : Int) * (6939348751832227582120756 : Int) * (351351362551822175256084547797310722088064467407531 : Int) = (220594533714036447378492112515095803800823578100 : Int) * 5651639846916694795883889 * 62168038316083642754722779 := rfl
  have hBridge23 : ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH4) = N3.frac (220594533714036447378492112515095803800823578100) (351351362551822175256084547797310722088064467407531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351351362551822175256084547797310722088064467407531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2459459537862755226792591834581175054616451271852717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351351362551822175256084547797310722088064467407531 + (220594533714036447378492112515095803800823578100 : Int) * 7) * (2459459537862755226792591834581175054616451271852717 : Int) = (352895524287820430387733992584916392714670232454231 : Int) * 7 * 351351362551822175256084547797310722088064467407531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH4)) = N3.frac (352895524287820430387733992584916392714670232454231) (2459459537862755226792591834581175054616451271852717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2459459537862755226792591834581175054616451271852717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2459459537862755226792591834581175054616451271852717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352895524287820430387733992584916392714670232454231 : Int) * 2459459537862755226792591834581175054616451271852717 = (352895524287820430387733992584916392714670232454231 : Int) * 2459459537862755226792591834581175054616451271852717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH4)) = q11EdgeS000G020082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 3 2 q11EdgeS000G020082P00LogH4 q11EdgeS000G020082P00LogH3 q11EdgeS000G020082P00LogH4_exact hBridge32
theorem q11EdgeS000G020082P00LogH2_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 2 4 = q11EdgeS000G020082P00LogH2 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH2 = N3.frac (1993724342488983366013335132712978032200210368697057442724192286547167425184) (9928556804331762055808257972967854281532931169105039629064270127667600840295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P00LogH3 = N3.frac (352895524287820430387733992584916392714670232454231) (2459459537862755226792591834581175054616451271852717) := rfl
  have hInt19 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2459459537862755226792591834581175054616451271852717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1985711360866352411161651594593570856306586233821007925812854025533520168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31788938934045053818225 : Int) * (352895524287820430387733992584916392714670232454231 : Int) * (1985711360866352411161651594593570856306586233821007925812854025533520168059 : Int) = (1602596324526190970336707623881435178724826975209903382267652202729451425 : Int) * 5651639846916694795883889 * 2459459537862755226792591834581175054616451271852717 := rfl
  have hBridge23 : ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH3) = N3.frac (1602596324526190970336707623881435178724826975209903382267652202729451425) (1985711360866352411161651594593570856306586233821007925812854025533520168059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1985711360866352411161651594593570856306586233821007925812854025533520168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9928556804331762055808257972967854281532931169105039629064270127667600840295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1985711360866352411161651594593570856306586233821007925812854025533520168059 + (1602596324526190970336707623881435178724826975209903382267652202729451425 : Int) * 5) * (9928556804331762055808257972967854281532931169105039629064270127667600840295 : Int) = (1993724342488983366013335132712978032200210368697057442724192286547167425184 : Int) * 5 * 1985711360866352411161651594593570856306586233821007925812854025533520168059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH3)) = N3.frac (1993724342488983366013335132712978032200210368697057442724192286547167425184) (9928556804331762055808257972967854281532931169105039629064270127667600840295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9928556804331762055808257972967854281532931169105039629064270127667600840295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9928556804331762055808257972967854281532931169105039629064270127667600840295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1993724342488983366013335132712978032200210368697057442724192286547167425184 : Int) * 9928556804331762055808257972967854281532931169105039629064270127667600840295 = (1993724342488983366013335132712978032200210368697057442724192286547167425184 : Int) * 9928556804331762055808257972967854281532931169105039629064270127667600840295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH3)) = q11EdgeS000G020082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 2 3 q11EdgeS000G020082P00LogH3 q11EdgeS000G020082P00LogH2 q11EdgeS000G020082P00LogH3_exact hBridge32
theorem q11EdgeS000G020082P00LogH1_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 1 5 = q11EdgeS000G020082P00LogH1 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH1 = N3.frac (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497) (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P00LogH2 = N3.frac (1993724342488983366013335132712978032200210368697057442724192286547167425184) (9928556804331762055808257972967854281532931169105039629064270127667600840295) := rfl
  have hInt19 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9928556804331762055808257972967854281532931169105039629064270127667600840295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31788938934045053818225 : Int) * (1993724342488983366013335132712978032200210368697057442724192286547167425184 : Int) * (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) = (12675676274940283736811387572825411571778245967165110133401517731527722819587246581583776244635680 : Int) * 5651639846916694795883889 * 9928556804331762055808257972967854281532931169105039629064270127667600840295 := rfl
  have hBridge23 : ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH2) = N3.frac (12675676274940283736811387572825411571778245967165110133401517731527722819587246581583776244635680) (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 + (12675676274940283736811387572825411571778245967165110133401517731527722819587246581583776244635680 : Int) * 3) * (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) = (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497 : Int) * 3 * 11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH2)) = N3.frac (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497) (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497 : Int) * 11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 = (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497 : Int) * 11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH2)) = q11EdgeS000G020082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 1 4 q11EdgeS000G020082P00LogH2 q11EdgeS000G020082P00LogH1 q11EdgeS000G020082P00LogH2_exact hBridge32
theorem q11EdgeS000G020082P00LogH0_exact : hsum (q11EdgeS000G020082P00LogY ^ 2) 0 6 = q11EdgeS000G020082P00LogH0 := by
  have hBridge1 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt2 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge6 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge8 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P00LogH0 = N3.frac (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764) (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P00LogH1 = N3.frac (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497) (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451) := rfl
  have hInt19 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31788938934045053818225 : Int) * (3753517493457424829814499945628441582786205166644344610392761809917844487581931795506919829821469497 : Int) * (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) = (119320338387387932738723069764387913769796597810513245492843077066386567909090311736849784669537482600019120618920220182825 : Int) * 5651639846916694795883889 * 11222525451547453638233065674166848513643280762031538500778080876558950294287033646776008160730501451 := rfl
  have hBridge23 : ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH1) = N3.frac (119320338387387932738723069764387913769796597810513245492843077066386567909090311736849784669537482600019120618920220182825) (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 + (119320338387387932738723069764387913769796597810513245492843077066386567909090311736849784669537482600019120618920220182825 : Int) * 1) * (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) = (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764 : Int) * 1 * 63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH1)) = N3.frac (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764) (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764 : Int) * 63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 = (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764 : Int) * 63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P00LogY ^ 2) * q11EdgeS000G020082P00LogH1)) = q11EdgeS000G020082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 0 5 q11EdgeS000G020082P00LogH1 q11EdgeS000G020082P00LogH0 q11EdgeS000G020082P00LogH1_exact hBridge32
theorem q11EdgeS000G020082P00LogP0_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P00LogP0 := by
  have hBridge1 : q11EdgeS000G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P00LogP1_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P00LogP1 := by
  have hBridge1 : q11EdgeS000G020082P00LogP1 = N3.frac (31788938934045053818225) (5651639846916694795883889) := rfl
  have hBridge2 : q11EdgeS000G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt4 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge8 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge10 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31788938934045053818225 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 1 * 5651639846916694795883889 := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogP0 * (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31788938934045053818225 : Int) * 5651639846916694795883889 = (31788938934045053818225 : Int) * 5651639846916694795883889 := rfl
  have hBridge19 : (q11EdgeS000G020082P00LogP0 * (q11EdgeS000G020082P00LogY ^ 2)) = q11EdgeS000G020082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 0 q11EdgeS000G020082P00LogP0 q11EdgeS000G020082P00LogP1 q11EdgeS000G020082P00LogP0_exact hBridge19
theorem q11EdgeS000G020082P00LogP2_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P00LogP2 := by
  have hBridge1 : q11EdgeS000G020082P00LogP2 = N3.frac (1010536638552445482508598152390836651342150625) (31941032959256561386916777072482792917096769764321) := rfl
  have hBridge2 : q11EdgeS000G020082P00LogP1 = N3.frac (31788938934045053818225) (5651639846916694795883889) := rfl
  have hBridge3 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt4 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge8 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge10 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge9.trans hBridge8
  have hInt11 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31941032959256561386916777072482792917096769764321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31788938934045053818225 : Int) * (31788938934045053818225 : Int) * (31941032959256561386916777072482792917096769764321 : Int) = (1010536638552445482508598152390836651342150625 : Int) * 5651639846916694795883889 * 5651639846916694795883889 := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogP1 * (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (1010536638552445482508598152390836651342150625) (31941032959256561386916777072482792917096769764321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31941032959256561386916777072482792917096769764321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31941032959256561386916777072482792917096769764321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010536638552445482508598152390836651342150625 : Int) * 31941032959256561386916777072482792917096769764321 = (1010536638552445482508598152390836651342150625 : Int) * 31941032959256561386916777072482792917096769764321 := rfl
  have hBridge19 : (q11EdgeS000G020082P00LogP1 * (q11EdgeS000G020082P00LogY ^ 2)) = q11EdgeS000G020082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 1 q11EdgeS000G020082P00LogP1 q11EdgeS000G020082P00LogP2 q11EdgeS000G020082P00LogP1_exact hBridge19
theorem q11EdgeS000G020082P00LogP3_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P00LogP3 := by
  have hBridge1 : q11EdgeS000G020082P00LogP3 = N3.frac (32123887493558848133853036202195697208842062962000170706539320140625) (180519214624213855560150144963051896027871475801909811437532184139410924369) := rfl
  have hBridge2 : q11EdgeS000G020082P00LogP2 = N3.frac (1010536638552445482508598152390836651342150625) (31941032959256561386916777072482792917096769764321) := rfl
  have hBridge3 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt4 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge8 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge10 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge9.trans hBridge8
  have hInt11 : (31941032959256561386916777072482792917096769764321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180519214624213855560150144963051896027871475801909811437532184139410924369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1010536638552445482508598152390836651342150625 : Int) * (31788938934045053818225 : Int) * (180519214624213855560150144963051896027871475801909811437532184139410924369 : Int) = (32123887493558848133853036202195697208842062962000170706539320140625 : Int) * 31941032959256561386916777072482792917096769764321 * 5651639846916694795883889 := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogP2 * (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (32123887493558848133853036202195697208842062962000170706539320140625) (180519214624213855560150144963051896027871475801909811437532184139410924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180519214624213855560150144963051896027871475801909811437532184139410924369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180519214624213855560150144963051896027871475801909811437532184139410924369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32123887493558848133853036202195697208842062962000170706539320140625 : Int) * 180519214624213855560150144963051896027871475801909811437532184139410924369 = (32123887493558848133853036202195697208842062962000170706539320140625 : Int) * 180519214624213855560150144963051896027871475801909811437532184139410924369 := rfl
  have hBridge19 : (q11EdgeS000G020082P00LogP2 * (q11EdgeS000G020082P00LogY ^ 2)) = q11EdgeS000G020082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 2 q11EdgeS000G020082P00LogP2 q11EdgeS000G020082P00LogP3 q11EdgeS000G020082P00LogP2_exact hBridge19
theorem q11EdgeS000G020082P00LogP4_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P00LogP4 := by
  have hBridge1 : q11EdgeS000G020082P00LogP4 = N3.frac (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625) (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041) := rfl
  have hBridge2 : q11EdgeS000G020082P00LogP3 = N3.frac (32123887493558848133853036202195697208842062962000170706539320140625) (180519214624213855560150144963051896027871475801909811437532184139410924369) := rfl
  have hBridge3 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt4 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge8 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge10 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge9.trans hBridge8
  have hInt11 : (180519214624213855560150144963051896027871475801909811437532184139410924369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32123887493558848133853036202195697208842062962000170706539320140625 : Int) * (31788938934045053818225 : Int) * (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 : Int) = (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625 : Int) * 180519214624213855560150144963051896027871475801909811437532184139410924369 * 5651639846916694795883889 := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogP3 * (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625) (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625 : Int) * 1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 = (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625 : Int) * 1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 := rfl
  have hBridge19 : (q11EdgeS000G020082P00LogP3 * (q11EdgeS000G020082P00LogY ^ 2)) = q11EdgeS000G020082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 3 q11EdgeS000G020082P00LogP3 q11EdgeS000G020082P00LogP4 q11EdgeS000G020082P00LogP3_exact hBridge19
theorem q11EdgeS000G020082P00LogP5_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P00LogP5 := by
  have hBridge1 : q11EdgeS000G020082P00LogP5 = N3.frac (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625) (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449) := rfl
  have hBridge2 : q11EdgeS000G020082P00LogP4 = N3.frac (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625) (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041) := rfl
  have hBridge3 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt4 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge8 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge10 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge9.trans hBridge8
  have hInt11 : (1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1021184297856875845450249177164253290451352653637530899255178043193635809942180800187890625 : Int) * (31788938934045053818225 : Int) * (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 : Int) = (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625 : Int) * 1020229586504313967112096879469713501240298251093776227343461897868995481298821240616000741884591041 * 5651639846916694795883889 := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogP4 * (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625) (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625 : Int) * 5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 = (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625 : Int) * 5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 := rfl
  have hBridge19 : (q11EdgeS000G020082P00LogP4 * (q11EdgeS000G020082P00LogY ^ 2)) = q11EdgeS000G020082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 4 q11EdgeS000G020082P00LogP4 q11EdgeS000G020082P00LogP5 q11EdgeS000G020082P00LogP4_exact hBridge19
theorem q11EdgeS000G020082P00LogP6_exact : (q11EdgeS000G020082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P00LogP6 := by
  have hBridge1 : q11EdgeS000G020082P00LogP6 = N3.frac (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625) (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161) := rfl
  have hBridge2 : q11EdgeS000G020082P00LogP5 = N3.frac (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625) (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449) := rfl
  have hBridge3 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hInt4 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge8 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge10 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge9.trans hBridge8
  have hInt11 : (5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32462365284977901574767460769365503857575528892898176097623317600552966679135672794218096465927844020064931640625 : Int) * (31788938934045053818225 : Int) * (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 : Int) = (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625 : Int) * 5765970184091123819980336840306464132836212942231511856984917694940712324970080899327221195878380142078799063731960885638449 * 5651639846916694795883889 := rfl
  have hBridge15 : (q11EdgeS000G020082P00LogP5 * (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625) (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625 : Int) * 32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 = (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625 : Int) * 32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 := rfl
  have hBridge19 : (q11EdgeS000G020082P00LogP5 * (q11EdgeS000G020082P00LogY ^ 2)) = q11EdgeS000G020082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00LogY ^ 2) 5 q11EdgeS000G020082P00LogP5 q11EdgeS000G020082P00LogP6 q11EdgeS000G020082P00LogP5_exact hBridge19
def q11EdgeS000G020082P00LogPositive : QI := ⟨((1689479794429 : Rat) / 1099511627776), ((1689479794431 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082P00LogPositive_exact : logPos q11EdgeS000G020082P00LogArgument q11EdgeS000G020082P00LogK = q11EdgeS000G020082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P00LogArgument q11EdgeS000G020082P00LogK q11EdgeS000G020082P00LogDown q11EdgeS000G020082P00LogUp q11EdgeS000G020082P00LogY q11EdgeS000G020082P00LogH0 q11EdgeS000G020082P00LogP6 q11EdgeS000G020082P00LogPositive
    q11EdgeS000G020082P00LogDown_exact q11EdgeS000G020082P00LogUp_exact q11EdgeS000G020082P00LogY_exact q11EdgeS000G020082P00LogH0_exact q11EdgeS000G020082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00LogDown = N3.frac (1277806156391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082P00LogUp = N3.frac (159725769549) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G020082P00LogY = N3.frac (178294528615) (2377317784167) := rfl
  have hBridge7 : q11EdgeS000G020082P00LogH0 = N3.frac (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764) (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939) := rfl
  have hBridge8 : q11EdgeS000G020082P00LogP6 = N3.frac (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625) (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277806156391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277806156390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377317784167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377317784166 rfl
  have hInt15 : (0 : Int) * 2377317784167 ≤ (178294528615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178294528615 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G020082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178294528615 : Int) * (63544992363389749952522428313135493374968138962357143672326937721414222142579980204336282939331719045466808821670489962205764 : Int) * (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) = (11329724459274350251307704986305622403915399776937282160335361381206010928068192890468168945609415490329122431488063604667565858015936860 : Int) * 2377317784167 * 63425672025002362019783705243371105461198342364546630426834094644347835574670889892599433154662181562866789701051569742022939 := rfl
  have hBridge21 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0) = N3.frac (11329724459274350251307704986305622403915399776937282160335361381206010928068192890468168945609415490329122431488063604667565858015936860) (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11329724459274350251307704986305622403915399776937282160335361381206010928068192890468168945609415490329122431488063604667565858015936860 : Int) * (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) = (22659448918548700502615409972611244807830799553874564320670722762412021856136385780936337891218830980658244862976127209335131716031873720 : Int) * 1 * 150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) = N3.frac (22659448918548700502615409972611244807830799553874564320670722762412021856136385780936337891218830980658244862976127209335131716031873720) (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77470098831014214209030521061457088845319791519615039174680713745513055336550044691047230281494011402689758232574360424448699257538326291610239271510773149266887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178294528615 : Int) * (1031944147698826574204448190348292174478757733328477490415274935657802023201277430876650477335285225153302610629158717276583769775390625 : Int) * (77470098831014214209030521061457088845319791519615039174680713745513055336550044691047230281494011402689758232574360424448699257538326291610239271510773149266887 : Int) = (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * 2377317784167 * 32587186848542985536898605254700362670481259880923293835321144291332329611638300706837110870429686689008506805293784731963556962690189625419038048161 := rfl
  have hBridge31 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) = N3.frac (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375) (77470098831014214209030521061457088845319791519615039174680713745513055336550044691047230281494011402689758232574360424448699257538326291610239271510773149266887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377317784167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178294528615 : Int) * (178294528615 : Int) * (5651639846916694795883889 : Int) = (31788938934045053818225 : Int) * 2377317784167 * 2377317784167 := rfl
  have hBridge36 : (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) = N3.frac (31788938934045053818225) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G020082P00LogY ^ 2) = (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogY) := pow_two q11EdgeS000G020082P00LogY
  have hBridge38 : (q11EdgeS000G020082P00LogY ^ 2) = N3.frac (31788938934045053818225) (5651639846916694795883889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5651639846916694795883889 - (31788938934045053818225 : Int) * 1) * (5651639846916694795883889 : Int) = (5619850907982649742065664 : Int) * 1 * 5651639846916694795883889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2)) = N3.frac (5619850907982649742065664) (5651639846916694795883889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77470098831014214209030521061457088845319791519615039174680713745513055336550044691047230281494011402689758232574360424448699257538326291610239271510773149266887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5651639846916694795883889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77034350568977118754593345828691946953242310413817820777707256729937545877507264703823436294714498450157491339222903768305028146941261896227607557872152804851712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5619850907982649742065664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * 5651639846916694795883889 * (77034350568977118754593345828691946953242310413817820777707256729937545877507264703823436294714498450157491339222903768305028146941261896227607557872152804851712 : Int) = (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * 77470098831014214209030521061457088845319791519615039174680713745513055336550044691047230281494011402689758232574360424448699257538326291610239271510773149266887 * (5619850907982649742065664 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))) = N3.frac (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375) (77034350568977118754593345828691946953242310413817820777707256729937545877507264703823436294714498450157491339222903768305028146941261896227607557872152804851712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77034350568977118754593345828691946953242310413817820777707256729937545877507264703823436294714498450157491339222903768305028146941261896227607557872152804851712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * (38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 : Int) = (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * 1 * 77034350568977118754593345828691946953242310413817820777707256729937545877507264703823436294714498450157491339222903768305028146941261896227607557872152804851712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2)))) = N3.frac (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375) (38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G020082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G020082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G020082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G020082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((159725769549 : Int) * 1099511627776 - (1277806156391 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G020082P00LogUp - q11EdgeS000G020082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277806156391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277806156391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277806156391 : Int) = (1 : Int) * 1099511627776 * (1277806156391 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G020082P00LogUp - q11EdgeS000G020082P00LogDown) / q11EdgeS000G020082P00LogDown) = N3.frac (1) (1277806156391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (141229642709791384383421134019268569414277569091999338092463304004885500775429985290342966540309913825288734121908656908559218269392313476417280522765613475561472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22659448918548700502615409972611244807830799553874564320670722762412021856136385780936337891218830980658244862976127209335131716031873720 : Int) * 38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 - (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * 150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813) * (141229642709791384383421134019268569414277569091999338092463304004885500775429985290342966540309913825288734121908656908559218269392313476417280522765613475561472 : Int) = (21223787429881389583093062646501872152218201530753711261054412767956908977524440325155327463945637901855813910491224604993013657012574155217361919784339360132305 : Int) * 150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 * 38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) = N3.frac (21223787429881389583093062646501872152218201530753711261054412767956908977524440325155327463945637901855813910491224604993013657012574155217361919784339360132305) (141229642709791384383421134019268569414277569091999338092463304004885500775429985290342966540309913825288734121908656908559218269392313476417280522765613475561472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G020082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (141229642709791384383421134019268569414277569091999338092463304004885500775429985290342966540309913825288734121908656908559218269392313476417280522765613475561472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (67343541483779613677702490815767559725893768831252736135703708651011228931155197758838160772471386826176039753870323614387139448829800356110229741461569536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21223787429881389583093062646501872152218201530753711261054412767956908977524440325155327463945637901855813910491224604993013657012574155217361919784339360132305 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 141229642709791384383421134019268569414277569091999338092463304004885500775429985290342966540309913825288734121908656908559218269392313476417280522765613475561472) * (67343541483779613677702490815767559725893768831252736135703708651011228931155197758838160772471386826176039753870323614387139448829800356110229741461569536000000000000000000000 : Int) = (103478262301178958178708481011585749894796575030757859491278543391982178583977770581603535429805605913575476071920662272937999273504386546121438682203305756137146648016026694149 : Int) * 141229642709791384383421134019268569414277569091999338092463304004885500775429985290342966540309913825288734121908656908559218269392313476417280522765613475561472 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogK : Rat) * L2.lo)) = N3.frac (103478262301178958178708481011585749894796575030757859491278543391982178583977770581603535429805605913575476071920662272937999273504386546121438682203305756137146648016026694149) (67343541483779613677702490815767559725893768831252736135703708651011228931155197758838160772471386826176039753870323614387139448829800356110229741461569536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22659448918548700502615409972611244807830799553874564320670722762412021856136385780936337891218830980658244862976127209335131716031873720 : Int) * 38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 + (183989995370970221036417408734338545918983443394586769109229625248732266673665052803990643066609420525282230072574742070846559809662955911865234375 : Int) * 150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813) * (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 : Int) = (63671362289648216529177349284368417639646760040271351418917919212791129984328793085332803022998601499714907138725230024040637615363281089967898344383079115553165 : Int) * 150782978077781495099813356765784055900289315866577438785867491296828558399179055029752521038961732078468717500296694128903037167565006813 * 38517175284488559377296672914345973476621155206908910388853628364968772938753632351911718147357249225078745669611451884152514073470630948113803778936076402425856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) = N3.frac (63671362289648216529177349284368417639646760040271351418917919212791129984328793085332803022998601499714907138725230024040637615363281089967898344383079115553165) (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277806156391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((63671362289648216529177349284368417639646760040271351418917919212791129984328793085332803022998601499714907138725230024040637615363281089967898344383079115553165 : Int) * 1277806156391 + (1 : Int) * 423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416) * (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 : Int) = (63671362289979791804511778194800511142629427740439020384593523180297942309248828048196572702154298848750884140234369094721130247212524611498657602605595435628941 : Int) * 423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 * 1277806156391 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogUp - q11EdgeS000G020082P00LogDown) / q11EdgeS000G020082P00LogDown)) = N3.frac (63671362289979791804511778194800511142629427740439020384593523180297942309248828048196572702154298848750884140234369094721130247212524611498657602605595435628941) (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G020082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (202030624451338841033107472447302679177681306493758208407111125953033686793465593276514482317414160478528119261610970843161418346489401068330689224384708608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((63671362289979791804511778194800511142629427740439020384593523180297942309248828048196572702154298848750884140234369094721130247212524611498657602605595435628941 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416) * (202030624451338841033107472447302679177681306493758208407111125953033686793465593276514482317414160478528119261610970843161418346489401068330689224384708608000000000000000000000 : Int) = (310434786903696912080414063083067359296032252649786576109636921780455513358339660400873640020386230093729691788456076118346803111167463230711426390957361438452776806200462780913 : Int) * 423688928129374153150263402057805708242832707275998014277389912014656502326289955871028899620929741475866202365725970725677654808176940429251841568296840426684416 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogUp - q11EdgeS000G020082P00LogDown) / q11EdgeS000G020082P00LogDown)) + ((q11EdgeS000G020082P00LogK : Rat) * L2.hi)) = N3.frac (310434786903696912080414063083067359296032252649786576109636921780455513358339660400873640020386230093729691788456076118346803111167463230711426390957361438452776806200462780913) (202030624451338841033107472447302679177681306493758208407111125953033686793465593276514482317414160478528119261610970843161418346489401068330689224384708608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (67343541483779613677702490815767559725893768831252736135703708651011228931155197758838160772471386826176039753870323614387139448829800356110229741461569536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689479794429 : Int) * 67343541483779613677702490815767559725893768831252736135703708651011228931155197758838160772471386826176039753870323614387139448829800356110229741461569536000000000000000000000 ≤ (103478262301178958178708481011585749894796575030757859491278543391982178583977770581603535429805605913575476071920662272937999273504386546121438682203305756137146648016026694149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64356516805749417980797664283418811141371119068680981377213644473384342081652100946639087912908872537459725287522952305186008952075607171874756413615697916123631419635085082624 rfl
  have hInt114 : (103478262301178958178708481011585749894796575030757859491278543391982178583977770581603535429805605913575476071920662272937999273504386546121438682203305756137146648016026694149 : Int) * 1099511627776 < ((1689479794429 : Int)+1) * 67343541483779613677702490815767559725893768831252736135703708651011228931155197758838160772471386826176039753870323614387139448829800356110229741461569536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987024678030195696904826532348748584522649762571754758490064177626886849503096812199072859562514288716314466347371309201130496754193184235473327845871619876368580364914917375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogK : Rat) * L2.lo))) = N3.frac (1689479794429) 1099511627776 := root129_rdn_cert (1689479794429 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (202030624451338841033107472447302679177681306493758208407111125953033686793465593276514482317414160478528119261610970843161418346489401068330689224384708608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689479794431 : Int)-1) * 202030624451338841033107472447302679177681306493758208407111125953033686793465593276514482317414160478528119261610970843161418346489401068330689224384708608000000000000000000000 < (310434786903696912080414063083067359296032252649786576109636921780455513358339660400873640020386230093729691788456076118346803111167463230711426390957361438452776806200462780913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167002066791963734179521897537012430034485539529402481881438596692495995979946898762375820138093110187094488024176267511374751430993051570639799923894011652689322006156293439487 rfl
  have hInt118 : (310434786903696912080414063083067359296032252649786576109636921780455513358339660400873640020386230093729691788456076118346803111167463230711426390957361438452776806200462780913 : Int) * 1099511627776 ≤ (1689479794431 : Int) * 202030624451338841033107472447302679177681306493758208407111125953033686793465593276514482317414160478528119261610970843161418346489401068330689224384708608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35028557659375106853585574910290249143195766964355726525672529260537690813518694514138662179321050291433631237434703331786666915496349497690889300490696955310677993843706560512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogUp - q11EdgeS000G020082P00LogDown) / q11EdgeS000G020082P00LogDown)) + ((q11EdgeS000G020082P00LogK : Rat) * L2.hi))) = N3.frac (1689479794431) 1099511627776 := root129_rup_cert (1689479794431 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G020082P00LogPositive.lo = N3.frac (1689479794429) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G020082P00LogPositive.hi = N3.frac (1689479794431) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689479794429 : Int) * 1099511627776 = (1689479794429 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogK : Rat) * L2.lo))) = q11EdgeS000G020082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689479794431 : Int) * 1099511627776 = (1689479794431 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P00LogY * q11EdgeS000G020082P00LogP6) / ((1 : Rat) - (q11EdgeS000G020082P00LogY ^ 2))))) + ((q11EdgeS000G020082P00LogUp - q11EdgeS000G020082P00LogDown) / q11EdgeS000G020082P00LogDown)) + ((q11EdgeS000G020082P00LogK : Rat) * L2.hi))) = q11EdgeS000G020082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G020082P00LogValue : QI := ⟨((1689479794429 : Rat) / 1099511627776), ((1689479794431 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082P00LogValue_exact : logI q11EdgeS000G020082P00LogArgument = q11EdgeS000G020082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P00LogArgument q11EdgeS000G020082P00LogK q11EdgeS000G020082P00LogPositive q11EdgeS000G020082P00LogValue q11EdgeS000G020082P00LogK_exact q11EdgeS000G020082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00LogArgument = N3.frac (116273271752820682131048129649267814714465601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (116273271752820682131048129649267814714465601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116273271752820682131048129649267814714465600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P00LogPositive.lo = N3.frac (1689479794429) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082P00LogPositive.hi = N3.frac (1689479794431) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G020082P00LogValue.lo = N3.frac (1689479794429) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082P00LogValue.hi = N3.frac (1689479794431) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689479794429 : Int) * 1099511627776 = (1689479794429 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082P00LogPositive.lo = q11EdgeS000G020082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689479794431 : Int) * 1099511627776 = (1689479794431 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G020082P00LogPositive.hi = q11EdgeS000G020082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P00AtanMagnitude : Rat := ((3593835075569854895733 : Rat) / 60015552850000000000)
def q11EdgeS000G020082P00AtanReduced : Rat := ((60015552850000000000 : Rat) / 3593835075569854895733)
def q11EdgeS000G020082P00AtanRatio : Rat := ((60015552850000000000 : Rat) / 3593835075569854895733)
def q11EdgeS000G020082P00AtanDown : Rat := ((4590346859 : Rat) / 274877906944)
def q11EdgeS000G020082P00AtanUp : Rat := ((18361387437 : Rat) / 1099511627776)
def q11EdgeS000G020082P00AtanIndex : Nat := 0
theorem q11EdgeS000G020082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P00AtanArgument = q11EdgeS000G020082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P00AtanArgument = N3.frac (3593835075569854895733) (60015552850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (0 : Int) * 60015552850000000000 ≤ (3593835075569854895733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593835075569854895733 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P00AtanMagnitude = N3.frac (3593835075569854895733) (60015552850000000000) := rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593835075569854895733 : Int) * 60015552850000000000 = (3593835075569854895733 : Int) * 60015552850000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P00AtanArgument = q11EdgeS000G020082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P00AtanMagnitude = q11EdgeS000G020082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P00AtanMagnitude = N3.frac (3593835075569854895733) (60015552850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (1 : Int) * 60015552850000000000 < (3593835075569854895733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3533819522719854895732 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60015552850000000000 * (3593835075569854895733 : Int) = (60015552850000000000 : Int) * 1 * (3593835075569854895733 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P00AtanMagnitude) = N3.frac (60015552850000000000) (3593835075569854895733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P00AtanReduced = N3.frac (60015552850000000000) (3593835075569854895733) := rfl
  have hInt14 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60015552850000000000 : Int) * 3593835075569854895733 = (60015552850000000000 : Int) * 3593835075569854895733 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P00AtanMagnitude) = q11EdgeS000G020082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P00AtanIndex_exact : atIdx q11EdgeS000G020082P00AtanReduced = q11EdgeS000G020082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P00AtanReduced = N3.frac (60015552850000000000) (3593835075569854895733) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3593835075569854895733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593835075569854895732 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60015552850000000000 : Int) * 8 < (1 : Int) * 3593835075569854895733 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3113710652769854895732 rfl
  have hBridge13 : q11EdgeS000G020082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P00AtanIndex]
theorem q11EdgeS000G020082P00AtanRatio_exact : (q11EdgeS000G020082P00AtanReduced - (q11EdgeS000G020082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P00AtanReduced * ((q11EdgeS000G020082P00AtanIndex : Rat) / 4)) = q11EdgeS000G020082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P00AtanReduced = N3.frac (60015552850000000000) (3593835075569854895733) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60015552850000000000 : Int) * 1 - (0 : Int) * 3593835075569854895733) * (3593835075569854895733 : Int) = (60015552850000000000 : Int) * 3593835075569854895733 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P00AtanReduced - ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (60015552850000000000) (3593835075569854895733) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60015552850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3593835075569854895733 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P00AtanReduced * ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P00AtanReduced * ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60015552850000000000 : Int) * 1 * (3593835075569854895733 : Int) = (60015552850000000000 : Int) * 3593835075569854895733 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P00AtanReduced - ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P00AtanReduced * ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60015552850000000000) (3593835075569854895733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P00AtanRatio = N3.frac (60015552850000000000) (3593835075569854895733) := rfl
  have hInt35 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3593835075569854895733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60015552850000000000 : Int) * 3593835075569854895733 = (60015552850000000000 : Int) * 3593835075569854895733 := rfl
  have hBridge38 : ((q11EdgeS000G020082P00AtanReduced - ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P00AtanReduced * ((q11EdgeS000G020082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P00AtanDown_exact : rdn q11EdgeS000G020082P00AtanRatio = q11EdgeS000G020082P00AtanDown := by
  have hBridge1 : q11EdgeS000G020082P00AtanRatio = N3.frac (60015552850000000000) (3593835075569854895733) := rfl
  have hInt2 : 0 < (3593835075569854895733 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18361387436 : Int) * 3593835075569854895733 ≤ (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2355611738745003789412 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 < ((18361387436 : Int)+1) * 3593835075569854895733 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238223336824851106320 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P00AtanRatio) = N3.frac (18361387436) 1099511627776 := root129_rdn_cert (18361387436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18361387436 : Int) * 274877906944 = (4590346859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P00AtanRatio) = q11EdgeS000G020082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P00AtanUp_exact : rup q11EdgeS000G020082P00AtanRatio = q11EdgeS000G020082P00AtanUp := by
  have hBridge1 : q11EdgeS000G020082P00AtanRatio = N3.frac (60015552850000000000) (3593835075569854895733) := rfl
  have hInt2 : 0 < (3593835075569854895733 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18361387437 : Int)-1) * 3593835075569854895733 < (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355611738745003789411 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 ≤ (18361387437 : Int) * 3593835075569854895733 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238223336824851106321 rfl
  have hBridge5 : (rup q11EdgeS000G020082P00AtanRatio) = N3.frac (18361387437) 1099511627776 := root129_rup_cert (18361387437 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P00AtanUp = N3.frac (18361387437) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18361387437 : Int) * 1099511627776 = (18361387437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P00AtanRatio) = q11EdgeS000G020082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P00AtanH0 : Rat := ((1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739 : Rat) / (495 * 2 ^ 380))
def q11EdgeS000G020082P00AtanH1 : Rat := ((5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501 : Rat) / (495 * 2 ^ 304))
def q11EdgeS000G020082P00AtanH2 : Rat := ((42696050736190103741778522136294515658768468456914982995283521926513419 : Rat) / (495 * 2 ^ 228))
def q11EdgeS000G020082P00AtanH3 : Rat := ((565067522489049772992451599762073704167354742415 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G020082P00AtanH4 : Rat := ((830946859426484177117567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G020082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P00AtanP1 : Rat := ((21071284285931165881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G020082P00AtanP2 : Rat := ((443999021458529683215954030067938506161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G020082P00AtanP3 : Rat := ((9355629603827931033133930112489404874880367428828231492841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G020082P00AtanP4 : Rat := ((197135131056131902104896912252461675393257703251577842325911198279388234957921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G020082P00AtanP5 : Rat := ((4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G020082P00AtanP6 : Rat := ((87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G020082P00AtanH6_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 6 0 = q11EdgeS000G020082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P00AtanH5_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 5 1 = q11EdgeS000G020082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21071284285931165881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH6)) = q11EdgeS000G020082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P00AtanDown ^ 2) 5 0 q11EdgeS000G020082P00AtanH6 q11EdgeS000G020082P00AtanH5 q11EdgeS000G020082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d88d0190d9b0e880 : q11EdgeS000G020082P00AtanH4 = N3.frac (830946859426484177117567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanH4_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 4 2 = q11EdgeS000G020082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH4 = N3.frac (830946859426484177117567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d88d0190d9b0e880
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21071284285931165881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-21071284285931165881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH5) = N3.frac (-21071284285931165881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-21071284285931165881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830946859426484177117567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH5)) = N3.frac (830946859426484177117567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830946859426484177117567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830946859426484177117567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH5)) = q11EdgeS000G020082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P00AtanDown ^ 2) 4 1 q11EdgeS000G020082P00AtanH5 q11EdgeS000G020082P00AtanH4 q11EdgeS000G020082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c9aad2ad7405cda : q11EdgeS000G020082P00AtanH3 = N3.frac (565067522489049772992451599762073704167354742415) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanH3_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 3 3 = q11EdgeS000G020082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH3 = N3.frac (565067522489049772992451599762073704167354742415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c9aad2ad7405cda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P00AtanH4 = N3.frac (830946859426484177117567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d88d0190d9b0e880
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21071284285931165881 : Int) * (830946859426484177117567 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-17509117501477129518520591418052834316131527 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH4) = N3.frac (-17509117501477129518520591418052834316131527) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-17509117501477129518520591418052834316131527 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565067522489049772992451599762073704167354742415 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH4)) = N3.frac (565067522489049772992451599762073704167354742415) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565067522489049772992451599762073704167354742415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565067522489049772992451599762073704167354742415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH4)) = q11EdgeS000G020082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P00AtanDown ^ 2) 3 2 q11EdgeS000G020082P00AtanH4 q11EdgeS000G020082P00AtanH3 q11EdgeS000G020082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82a051235de74761 : q11EdgeS000G020082P00AtanH2 = N3.frac (42696050736190103741778522136294515658768468456914982995283521926513419) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanH2_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 2 4 = q11EdgeS000G020082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH2 = N3.frac (42696050736190103741778522136294515658768468456914982995283521926513419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_82a051235de74761
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P00AtanH3 = N3.frac (565067522489049772992451599762073704167354742415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c9aad2ad7405cda
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21071284285931165881 : Int) * (565067522489049772992451599762073704167354742415 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-1700956915301938594805952308915865654553661677856762956919341648945 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH3) = N3.frac (-1700956915301938594805952308915865654553661677856762956919341648945) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-1700956915301938594805952308915865654553661677856762956919341648945 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42696050736190103741778522136294515658768468456914982995283521926513419 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH3)) = N3.frac (42696050736190103741778522136294515658768468456914982995283521926513419) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42696050736190103741778522136294515658768468456914982995283521926513419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42696050736190103741778522136294515658768468456914982995283521926513419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH3)) = q11EdgeS000G020082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P00AtanDown ^ 2) 2 3 q11EdgeS000G020082P00AtanH3 q11EdgeS000G020082P00AtanH2 q11EdgeS000G020082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae66cd3ab2e66fb7 : q11EdgeS000G020082P00AtanH1 = N3.frac (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanH1_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 1 5 = q11EdgeS000G020082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH1 = N3.frac (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ae66cd3ab2e66fb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P00AtanH2 = N3.frac (42696050736190103741778522136294515658768468456914982995283521926513419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_82a051235de74761
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-21071284285931165881 : Int) * (42696050736190103741778522136294515658768468456914982995283521926513419 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-899660622948802319445642627975221850004215136598576317075263855372498330155805100061457139 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH2) = N3.frac (-899660622948802319445642627975221850004215136598576317075263855372498330155805100061457139) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-899660622948802319445642627975221850004215136598576317075263855372498330155805100061457139 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH2)) = N3.frac (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH2)) = q11EdgeS000G020082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P00AtanDown ^ 2) 1 4 q11EdgeS000G020082P00AtanH2 q11EdgeS000G020082P00AtanH1 q11EdgeS000G020082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33dae24ee2d96454 : q11EdgeS000G020082P00AtanH0 = N3.frac (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanH0_exact : hsum (-q11EdgeS000G020082P00AtanDown ^ 2) 0 6 = q11EdgeS000G020082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge8 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (-21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P00AtanH0 = N3.frac (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_33dae24ee2d96454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P00AtanH1 = N3.frac (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ae66cd3ab2e66fb7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-21071284285931165881 : Int) * (5376875316900094465429250974772783123325872344141473125362335522440194133045053099224107615501 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-113297668372408118265903282495935328999344078230878002054623245436307170088952045206379412573485840286011797921381 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH1) = N3.frac (-113297668372408118265903282495935328999344078230878002054623245436307170088952045206379412573485840286011797921381) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-113297668372408118265903282495935328999344078230878002054623245436307170088952045206379412573485840286011797921381 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH1)) = N3.frac (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P00AtanDown ^ 2)) * q11EdgeS000G020082P00AtanH1)) = q11EdgeS000G020082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P00AtanDown ^ 2) 0 5 q11EdgeS000G020082P00AtanH1 q11EdgeS000G020082P00AtanH0 q11EdgeS000G020082P00AtanH1_exact hBridge33
theorem q11EdgeS000G020082P00AtanP0_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ac2b0174c83c94a : q11EdgeS000G020082P00AtanP1 = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanP1_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP1 = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5ac2b0174c83c94a
  have hBridge2 : q11EdgeS000G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge10 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21071284285931165881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00AtanP0 * (q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21071284285931165881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (21071284285931165881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P00AtanP0 * (q11EdgeS000G020082P00AtanDown ^ 2)) = q11EdgeS000G020082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00AtanDown ^ 2) 0 q11EdgeS000G020082P00AtanP0 q11EdgeS000G020082P00AtanP1 q11EdgeS000G020082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94e4a60d41ae52a1 : q11EdgeS000G020082P00AtanP2 = N3.frac (443999021458529683215954030067938506161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanP2_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP2 = N3.frac (443999021458529683215954030067938506161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_94e4a60d41ae52a1
  have hBridge2 : q11EdgeS000G020082P00AtanP1 = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5ac2b0174c83c94a
  have hBridge3 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge10 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21071284285931165881 : Int) * (21071284285931165881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (443999021458529683215954030067938506161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00AtanP1 * (q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (443999021458529683215954030067938506161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443999021458529683215954030067938506161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (443999021458529683215954030067938506161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P00AtanP1 * (q11EdgeS000G020082P00AtanDown ^ 2)) = q11EdgeS000G020082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00AtanDown ^ 2) 1 q11EdgeS000G020082P00AtanP1 q11EdgeS000G020082P00AtanP2 q11EdgeS000G020082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc035b25a7b984a6 : q11EdgeS000G020082P00AtanP3 = N3.frac (9355629603827931033133930112489404874880367428828231492841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanP3_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP3 = N3.frac (9355629603827931033133930112489404874880367428828231492841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cc035b25a7b984a6
  have hBridge2 : q11EdgeS000G020082P00AtanP2 = N3.frac (443999021458529683215954030067938506161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_94e4a60d41ae52a1
  have hBridge3 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge10 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443999021458529683215954030067938506161 : Int) * (21071284285931165881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (9355629603827931033133930112489404874880367428828231492841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00AtanP2 * (q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (9355629603827931033133930112489404874880367428828231492841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9355629603827931033133930112489404874880367428828231492841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (9355629603827931033133930112489404874880367428828231492841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P00AtanP2 * (q11EdgeS000G020082P00AtanDown ^ 2)) = q11EdgeS000G020082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00AtanDown ^ 2) 2 q11EdgeS000G020082P00AtanP2 q11EdgeS000G020082P00AtanP3 q11EdgeS000G020082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2bac618fe02d2e92 : q11EdgeS000G020082P00AtanP4 = N3.frac (197135131056131902104896912252461675393257703251577842325911198279388234957921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanP4_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP4 = N3.frac (197135131056131902104896912252461675393257703251577842325911198279388234957921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2bac618fe02d2e92
  have hBridge2 : q11EdgeS000G020082P00AtanP3 = N3.frac (9355629603827931033133930112489404874880367428828231492841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cc035b25a7b984a6
  have hBridge3 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge10 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9355629603827931033133930112489404874880367428828231492841 : Int) * (21071284285931165881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (197135131056131902104896912252461675393257703251577842325911198279388234957921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00AtanP3 * (q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (197135131056131902104896912252461675393257703251577842325911198279388234957921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197135131056131902104896912252461675393257703251577842325911198279388234957921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (197135131056131902104896912252461675393257703251577842325911198279388234957921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P00AtanP3 * (q11EdgeS000G020082P00AtanDown ^ 2)) = q11EdgeS000G020082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00AtanDown ^ 2) 3 q11EdgeS000G020082P00AtanP3 q11EdgeS000G020082P00AtanP4 q11EdgeS000G020082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1560eb0242a6118d : q11EdgeS000G020082P00AtanP5 = N3.frac (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanP5_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP5 = N3.frac (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1560eb0242a6118d
  have hBridge2 : q11EdgeS000G020082P00AtanP4 = N3.frac (197135131056131902104896912252461675393257703251577842325911198279388234957921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2bac618fe02d2e92
  have hBridge3 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge10 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197135131056131902104896912252461675393257703251577842325911198279388234957921 : Int) * (21071284285931165881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00AtanP4 * (q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P00AtanP4 * (q11EdgeS000G020082P00AtanDown ^ 2)) = q11EdgeS000G020082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00AtanDown ^ 2) 4 q11EdgeS000G020082P00AtanP4 q11EdgeS000G020082P00AtanP5 q11EdgeS000G020082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26e44cdde076360f : q11EdgeS000G020082P00AtanP6 = N3.frac (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanP6_exact : (q11EdgeS000G020082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P00AtanP6 = N3.frac (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_26e44cdde076360f
  have hBridge2 : q11EdgeS000G020082P00AtanP5 = N3.frac (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1560eb0242a6118d
  have hBridge3 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4590346859 : Int) * (4590346859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21071284285931165881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P00AtanDown ^ 2) = (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanDown) := pow_two q11EdgeS000G020082P00AtanDown
  have hBridge10 : (q11EdgeS000G020082P00AtanDown ^ 2) = N3.frac (21071284285931165881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4153890389228053109696006251766031740990465407866464421164472526799478544756320633517112505893401 : Int) * (21071284285931165881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P00AtanP5 * (q11EdgeS000G020082P00AtanDown ^ 2)) = N3.frac (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P00AtanP5 * (q11EdgeS000G020082P00AtanDown ^ 2)) = q11EdgeS000G020082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P00AtanDown ^ 2) 5 q11EdgeS000G020082P00AtanP5 q11EdgeS000G020082P00AtanP6 q11EdgeS000G020082P00AtanP5_exact hBridge19
def q11EdgeS000G020082P00AtanSeries : QI := ⟨((5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Rat) / (6435 * 2 ^ 494)), ((5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G020082P00AtanShifted : QI := ⟨((5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Rat) / (6435 * 2 ^ 494)), ((5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G020082P00AtanPositive : QI := ⟨((9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759 : Rat) / (122737884521484375 * 2 ^ 494)), ((9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS000G020082P00AtanValue : QI := ⟨((1708749145307 : Rat) / 1099511627776), ((1708749145309 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_45182f9787fb0fa9 : q11EdgeS000G020082P00AtanSeries.lo = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1483fc292d3c4dc : q11EdgeS000G020082P00AtanSeries.hi = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanSeries_exact : atser q11EdgeS000G020082P00AtanRatio = q11EdgeS000G020082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P00AtanRatio q11EdgeS000G020082P00AtanDown q11EdgeS000G020082P00AtanUp q11EdgeS000G020082P00AtanH0 q11EdgeS000G020082P00AtanP6 q11EdgeS000G020082P00AtanSeries
    q11EdgeS000G020082P00AtanDown_exact q11EdgeS000G020082P00AtanUp_exact q11EdgeS000G020082P00AtanH0_exact q11EdgeS000G020082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00AtanDown = N3.frac (4590346859) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082P00AtanUp = N3.frac (18361387437) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P00AtanH0 = N3.frac (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_33dae24ee2d96454
  have hBridge7 : q11EdgeS000G020082P00AtanP6 = N3.frac (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_26e44cdde076360f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4590346859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4590346859 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (4590346859 : Int) * (1218886269032581792511616899815697116765655089601793878287595703948415710135606001245422482847928591797169041652195739 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (5595110756531940799916290357080302938840581079630958089962893238281503953047233471878475182268970386012428075440196880971833801 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanH0) = N3.frac (5595110756531940799916290357080302938840581079630958089962893238281503953047233471878475182268970386012428075440196880971833801) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4590346859 : Int) * (87527805284021569775345810643904209424350808835586097670310572027352864712636060668918994257036030571629631434251281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) = N3.frac (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) / (13 : Rat)) = N3.frac (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((5595110756531940799916290357080302938840581079630958089962893238281503953047233471878475182268970386012428075440196880971833801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanH0) - ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) / (13 : Rat))) = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((5595110756531940799916290357080302938840581079630958089962893238281503953047233471878475182268970386012428075440196880971833801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (401782986060672015706507977528054455227946933452542090864977351860252484618300878701705744213224381584308053165543032755076379 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (5495810008954691105773791784130620790002335088817349406887815045111005885252972048992892448238116958259342986664136714054237355663846145918963078014773 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanH0) + ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) / (13 : Rat))) = N3.frac (5495810008954691105773791784130620790002335088817349406887815045111005885252972048992892448238116958259342986664136714054237355663846145918963078014773) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18361387437 : Int) * 274877906944 - (4590346859 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G020082P00AtanUp - q11EdgeS000G020082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((5495810008954691105773791784130620790002335088817349406887815045111005885252972048992892448238116958259342986664136714054237355663846145918963078014773 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanH0) + ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P00AtanUp - q11EdgeS000G020082P00AtanDown)) = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P00AtanSeries.lo = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45182f9787fb0fa9
  have hBridge52 : q11EdgeS000G020082P00AtanSeries.hi = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1483fc292d3c4dc
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanH0) - ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) / (13 : Rat))) = q11EdgeS000G020082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanH0) + ((q11EdgeS000G020082P00AtanDown * q11EdgeS000G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P00AtanUp - q11EdgeS000G020082P00AtanDown)) = q11EdgeS000G020082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d54a6c344f8deeba : q11EdgeS000G020082P00AtanShifted.lo = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31ddd53b9894bfdf : q11EdgeS000G020082P00AtanShifted.hi = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanShifted_exact : atanS q11EdgeS000G020082P00AtanReduced = q11EdgeS000G020082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P00AtanReduced q11EdgeS000G020082P00AtanRatio q11EdgeS000G020082P00AtanIndex q11EdgeS000G020082P00AtanSeries q11EdgeS000G020082P00AtanShifted
    q11EdgeS000G020082P00AtanIndex_exact q11EdgeS000G020082P00AtanRatio_exact q11EdgeS000G020082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00AtanSeries.lo = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45182f9787fb0fa9
  have hBridge5 : q11EdgeS000G020082P00AtanSeries.hi = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1483fc292d3c4dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P00AtanSeries.lo) = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P00AtanSeries.hi) = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P00AtanShifted.lo = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d54a6c344f8deeba
  have hBridge17 : q11EdgeS000G020082P00AtanShifted.hi = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_31ddd53b9894bfdf
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P00AtanSeries.lo) = q11EdgeS000G020082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P00AtanSeries.hi) = q11EdgeS000G020082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_55c24a2a0f27a4ba : q11EdgeS000G020082P00AtanPositive.lo = N3.frac (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_037aab99df3bfa5e : q11EdgeS000G020082P00AtanPositive.hi = N3.frac (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P00AtanPositive_exact : atanP q11EdgeS000G020082P00AtanMagnitude = q11EdgeS000G020082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P00AtanMagnitude q11EdgeS000G020082P00AtanReduced q11EdgeS000G020082P00AtanShifted q11EdgeS000G020082P00AtanPositive
    q11EdgeS000G020082P00AtanReduced_exact q11EdgeS000G020082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00AtanMagnitude = N3.frac (3593835075569854895733) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (1 : Int) * 60015552850000000000 < (3593835075569854895733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3533819522719854895732 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P00AtanShifted.lo = N3.frac (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d54a6c344f8deeba
  have hBridge24 : q11EdgeS000G020082P00AtanShifted.hi = N3.frac (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_31ddd53b9894bfdf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (5495810009254032365987694525934454307042930876245553064873280115057334808883526533409514248980775480585299373504681150952562018383993036253691737941813 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P00AtanShifted.hi) = N3.frac (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (5495810008954691105773394018974420724706785645919596632977139377646887868583015721414550798278344840389428297977365621916468890691212258316535552399563 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P00AtanShifted.lo) = N3.frac (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P00AtanPositive.lo = N3.frac (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55c24a2a0f27a4ba
  have hBridge46 : q11EdgeS000G020082P00AtanPositive.hi = N3.frac (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_037aab99df3bfa5e
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P00AtanShifted.hi) = q11EdgeS000G020082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P00AtanShifted.lo) = q11EdgeS000G020082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P00AtanValue_exact : atanI q11EdgeS000G020082P00AtanArgument = q11EdgeS000G020082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P00AtanArgument q11EdgeS000G020082P00AtanMagnitude q11EdgeS000G020082P00AtanPositive q11EdgeS000G020082P00AtanValue
    q11EdgeS000G020082P00AtanMagnitude_exact q11EdgeS000G020082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00AtanArgument = N3.frac (3593835075569854895733) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (0 : Int) * 60015552850000000000 ≤ (3593835075569854895733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593835075569854895733 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P00AtanPositive.lo = N3.frac (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55c24a2a0f27a4ba
  have hBridge10 : q11EdgeS000G020082P00AtanPositive.hi = N3.frac (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_037aab99df3bfa5e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1708749145307 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 863608252636398025665154618662449743311382041270894086952866095929992745016434148145423651525407908211113702172936227415627805040897596945848141407340711185150377984 rfl
  have hInt13 : (9756071520722728235371078726693364085458819146955066825909895291293539555901595381290512301813512448735090414994462634345273646727685079993068483096711006225639121759 : Int) * 1099511627776 < ((1708749145307 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5414032972764667602128776060624745624654939536244446336727969852566653236016438278565254402603832977543100767129017403313187108551671189287269759392659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P00AtanPositive.lo) = N3.frac (1708749145307) 1099511627776 := root129_rdn_cert (1708749145307 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1708749145309 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 863608287156437377265952346312911141412310226525994682894786919144762424091998240519093735164705643781116819236132348930533926470520993293687431649460923726810841087 rfl
  have hInt17 : (9756071520728437716836608101547481870536268132900139361890812347206065273452367092084535209352008694112125843296254230792097642804907372139959707810056731321355492513 : Int) * 1099511627776 ≤ (1708749145309 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5414032938244628250527978332974284226554011350989345740786049029351883556940874186191584318964535241973097650065821281798280987122047792939430469150539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS000G020082P00AtanPositive.hi) = N3.frac (1708749145309) 1099511627776 := root129_rup_cert (1708749145309 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P00AtanValue.lo = N3.frac (1708749145307) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P00AtanValue.hi = N3.frac (1708749145309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708749145307 : Int) * 1099511627776 = (1708749145307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P00AtanPositive.lo) = q11EdgeS000G020082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708749145309 : Int) * 1099511627776 = (1708749145309 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P00AtanPositive.hi) = q11EdgeS000G020082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P00 : EV := ⟨⟨((-487713040755 : Rat) / 1099511627776), ((-30482065047 : Rat) / 68719476736)⟩, ⟨((1689479794429 : Rat) / 2199023255552), ((1689479794431 : Rat) / 2199023255552)⟩, ⟨((1708749145307 : Rat) / 1099511627776), ((1708749145309 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P00AtU_exact : edge q11EdgeS000G020082P00U q11EdgeS000G020082Y = q11EdgeS000G020082P00 := by
  refine q11Edge082_exact q11EdgeS000G020082P00U q11EdgeS000G020082Y q11EdgeS000G020082P00LogArgument q11EdgeS000G020082P00AtanArgument q11EdgeS000G020082P00LogValue q11EdgeS000G020082P00AtanValue q11EdgeS000G020082P00
    q11EdgeS000G020082P00LogArgument_exact q11EdgeS000G020082P00AtanArgument_exact q11EdgeS000G020082P00LogValue_exact q11EdgeS000G020082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P00U = N3.frac (10781505226709564687199) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (10781505226709564687199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781505226709564687199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P00LogValue.lo = N3.frac (1689479794429) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082P00LogValue.hi = N3.frac (1689479794431) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689479794429 : Int) * (2199023255552 : Int) = (1689479794429 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) = N3.frac (1689479794429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689479794431 : Int) * (2199023255552 : Int) = (1689479794431 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) = N3.frac (1689479794431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P00AtanValue.lo = N3.frac (1708749145307) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P00AtanValue.hi = N3.frac (1708749145309) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689479794429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509543461123 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509543461123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781505226709564687199 : Int) * (-509543461123 : Int) * (10997834963346939622136228085760000 : Int) = (-5493645489333306375404037312264477 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5493645489333306375404037312264477) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1708749145307 : Int) * (8592058565114796579793928192 : Int) = (480710271738584006132578125 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.lo) = N3.frac (480710271738584006132578125) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5493645489333306375404037312264477 : Int) * 8592058565114796579793928192 + (480710271738584006132578125 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (-4878336341507918847554337312264477 : Int) * 10997834963346939622136228085760000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.lo)) = N3.frac (-4878336341507918847554337312264477) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689479794431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509543461121 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509543461121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781505226709564687199 : Int) * (-509543461121 : Int) * (10997834963346939622136228085760000 : Int) = (-5493645489311743364950618182890079 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5493645489311743364950618182890079) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (296277881555682640682549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1708749145309 : Int) * (296277881555682640682549248 : Int) = (16576216266867125928984375 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.hi) = N3.frac (16576216266867125928984375) (296277881555682640682549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (296277881555682640682549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5493645489311743364950618182890079 : Int) * 296277881555682640682549248 + (16576216266867125928984375 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (-4878336341485635650466718182890079 : Int) * 10997834963346939622136228085760000 * 296277881555682640682549248 := rfl
  have hBridge77 : ((q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.hi)) = N3.frac (-4878336341485635650466718182890079) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-487713040755 : Int) * 10997834963346939622136228085760000 ≤ (-4878336341507918847554337312264477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5401408666871093735354600257486848 rfl
  have hInt80 : (-4878336341507918847554337312264477 : Int) * 1099511627776 < ((-487713040755 : Int)+1) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5596426296475845886781627828273151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.lo))) = N3.frac (-487713040755) 1099511627776 := root129_rdn_cert (-487713040755 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-487713040752 : Int)-1) * 10997834963346939622136228085760000 < (-4878336341485635650466718182890079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7906373042038745925842425606045695 rfl
  have hInt84 : (-4878336341485635650466718182890079 : Int) * 1099511627776 ≤ (-487713040752 : Int) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3091461921308193696293802479714304 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.hi))) = N3.frac (-487713040752) 1099511627776 := root129_rup_cert (-487713040752 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P00.g.lo = N3.frac (-487713040755) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-487713040755 : Int) * 1099511627776 = (-487713040755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.lo))) = q11EdgeS000G020082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P00.g.hi = N3.frac (-30482065047) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-487713040752 : Int) * 68719476736 = (-30482065047 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P00AtanValue.hi))) = q11EdgeS000G020082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P00.l.lo = N3.frac (1689479794429) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689479794429 : Int) * 2199023255552 = (1689479794429 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.lo) = q11EdgeS000G020082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P00.l.hi = N3.frac (1689479794431) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689479794431 : Int) * 2199023255552 = (1689479794431 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P00LogValue.hi) = q11EdgeS000G020082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P00.a.lo = N3.frac (1708749145307) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708749145307 : Int) * 1099511627776 = (1708749145307 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P00AtanValue.lo = q11EdgeS000G020082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P00.a.hi = N3.frac (1708749145309) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708749145309 : Int) * 1099511627776 = (1708749145309 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P00AtanValue.hi = q11EdgeS000G020082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P00_exact : edge (q11EdgeS000G020082X - pinnedEdge 0) q11EdgeS000G020082Y = q11EdgeS000G020082P00 := by
  rw [q11EdgeS000G020082P00U_exact]
  exact q11EdgeS000G020082P00AtU_exact

end Li2Lean.P0.Q11Data
end
