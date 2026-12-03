/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082P02U : Rat := ((9516974850264064544101 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082P02LogArgument : Rat := ((91178726847238344050564095803151268973898201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082P02AtanArgument : Rat := ((9516974850264064544101 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082P02U_exact : q11EdgeS002G008082X - pinnedEdge 2 = q11EdgeS002G008082P02U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (16 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (9516974850264064544101 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 2) = N3.frac (9516974850264064544101) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P02U = N3.frac (9516974850264064544101) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9516974850264064544101 : Int) * 5023108504669233245000 = (9516974850264064544101 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 2) = q11EdgeS002G008082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P02LogArgument_exact : q11EdgeS002G008082P02U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P02LogArgument := by
  have hBridge1 : q11EdgeS002G008082P02U = N3.frac (9516974850264064544101) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9516974850264064544101 : Int) * (9516974850264064544101 : Int) * (25231619049680380424685904096213230025000000 : Int) = (90572810300558713750041595803151268973898201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082P02U * q11EdgeS002G008082P02U) = N3.frac (90572810300558713750041595803151268973898201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02U ^ 2) = (q11EdgeS002G008082P02U * q11EdgeS002G008082P02U) := pow_two q11EdgeS002G008082P02U
  have hBridge8 : (q11EdgeS002G008082P02U ^ 2) = N3.frac (90572810300558713750041595803151268973898201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90572810300558713750041595803151268973898201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (91178726847238344050564095803151268973898201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P02U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (91178726847238344050564095803151268973898201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P02LogArgument = N3.frac (91178726847238344050564095803151268973898201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91178726847238344050564095803151268973898201 : Int) * 25231619049680380424685904096213230025000000 = (91178726847238344050564095803151268973898201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P02U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P02AtanArgument_exact : q11EdgeS002G008082P02U / q11EdgeS002G008082Y = q11EdgeS002G008082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P02U = N3.frac (9516974850264064544101) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9516974850264064544101 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (9516974850264064544101 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P02U / q11EdgeS002G008082Y) = N3.frac (9516974850264064544101) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P02AtanArgument = N3.frac (9516974850264064544101) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9516974850264064544101 : Int) * 778406414850000000000 = (9516974850264064544101 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P02U / q11EdgeS002G008082Y) = q11EdgeS002G008082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P02LogK : Int := 2
def q11EdgeS002G008082P02LogDown : Rat := ((496658925141 : Rat) / 549755813888)
def q11EdgeS002G008082P02LogUp : Rat := ((993317850283 : Rat) / 1099511627776)
def q11EdgeS002G008082P02LogY : Rat := ((-53096888747 : Rat) / 1046414739029)
theorem q11EdgeS002G008082P02LogK_exact : logRed q11EdgeS002G008082P02LogArgument = q11EdgeS002G008082P02LogK := by
  have hBridge1 : q11EdgeS002G008082P02LogArgument = N3.frac (91178726847238344050564095803151268973898201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9113332230119628394183608965673349271341801 : Int) * 91178726847238344050564095803151268973898201 + (-32932568791646247752597698812401457544747554 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P02LogArgument.num = (91178726847238344050564095803151268973898201 : Int) ∧ q11EdgeS002G008082P02LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (9113332230119628394183608965673349271341801) (-32932568791646247752597698812401457544747554) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91178726847238344050564095803151268973898201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91178726847238344050564095803151268973898201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91178726847238344050564095803151268973898201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91178726847238344050564095803151268973898201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (91178726847238344050564095803151268973898201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P02LogArgument / pow2z (2 : Int)) = N3.frac (91178726847238344050564095803151268973898201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100926476198721521698743616384852920100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100926476198721521698743616384852920099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91178726847238344050564095803151268973898201 : Int) * 3 ≤ (4 : Int) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130169724253171054643282178129957873478305397 rfl
  have hBridge42 : (q11EdgeS002G008082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100926476198721521698743616384852920100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100926476198721521698743616384852920099999999 rfl
  have hInt45 : (2 : Int) * 100926476198721521698743616384852920100000000 ≤ (91178726847238344050564095803151268973898201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71683228144271988754205054639747966721694603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91178726847238344050564095803151268973898201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G008082P02LogDown_exact : rdn (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK) = q11EdgeS002G008082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogArgument = N3.frac (91178726847238344050564095803151268973898201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91178726847238344050564095803151268973898201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (91178726847238344050564095803151268973898201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK) = N3.frac (91178726847238344050564095803151268973898201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100926476198721521698743616384852920100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993317850282 : Int) * 100926476198721521698743616384852920100000000 ≤ (91178726847238344050564095803151268973898201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98803186714628379871886839368507769428030976 rfl
  have hInt18 : (91178726847238344050564095803151268973898201 : Int) * 1099511627776 < ((993317850282 : Int)+1) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123289484093141826856777016345150671969023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK)) = N3.frac (993317850282) 1099511627776 := root129_rdn_cert (993317850282 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P02LogDown = N3.frac (496658925141) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993317850282 : Int) * 549755813888 = (496658925141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK)) = q11EdgeS002G008082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P02LogUp_exact : rup (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK) = q11EdgeS002G008082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogArgument = N3.frac (91178726847238344050564095803151268973898201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91178726847238344050564095803151268973898201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (91178726847238344050564095803151268973898201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK) = N3.frac (91178726847238344050564095803151268973898201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100926476198721521698743616384852920100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993317850283 : Int)-1) * 100926476198721521698743616384852920100000000 < (91178726847238344050564095803151268973898201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98803186714628379871886839368507769428030975 rfl
  have hInt18 : (91178726847238344050564095803151268973898201 : Int) * 1099511627776 ≤ (993317850283 : Int) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2123289484093141826856777016345150671969024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK)) = N3.frac (993317850283) 1099511627776 := root129_rup_cert (993317850283 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P02LogUp = N3.frac (993317850283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993317850283 : Int) * 1099511627776 = (993317850283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P02LogArgument / pow2z q11EdgeS002G008082P02LogK)) = q11EdgeS002G008082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P02LogY_exact : logCoordinate q11EdgeS002G008082P02LogDown = q11EdgeS002G008082P02LogY := by
  have hBridge1 : q11EdgeS002G008082P02LogDown = N3.frac (496658925141) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((496658925141 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53096888747 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P02LogDown - (1 : Rat)) = N3.frac (-53096888747) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((496658925141 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1046414739029 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P02LogDown + (1 : Rat)) = N3.frac (1046414739029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53096888747 : Int) * 549755813888 * (1046414739029 : Int) = (-53096888747 : Int) * 549755813888 * (1046414739029 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P02LogDown - (1 : Rat)) / (q11EdgeS002G008082P02LogDown + (1 : Rat))) = N3.frac (-53096888747) (1046414739029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P02LogDown = ((q11EdgeS002G008082P02LogDown - (1 : Rat)) / (q11EdgeS002G008082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P02LogDown = N3.frac (-53096888747) (1046414739029) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt23 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53096888747 : Int) * 1046414739029 = (-53096888747 : Int) * 1046414739029 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P02LogDown = q11EdgeS002G008082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P02LogH0 : Rat := ((779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404 : Rat) / 779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495)
def q11EdgeS002G008082P02LogH1 : Rat := ((237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101 : Rat) / 711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695)
def q11EdgeS002G008082P02LogH2 : Rat := ((130214052630075450412165901361041164419946809103949300091787851531931897504 : Rat) / 649872691892036967672747585358385699871540313813401601983400402729442213895)
def q11EdgeS002G008082P02LogH3 : Rat := ((118938168806031975772107624304471512564830207420735 : Rat) / 830899748120459697471849612300769120296399301757733)
def q11EdgeS002G008082P02LogH4 : Rat := ((12070195382979933591561332 : Rat) / 108403396799655887410421259)
def q11EdgeS002G008082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P02LogP1 : Rat := ((2819279594611295230009 : Rat) / 1094983806057130175862841)
def q11EdgeS002G008082P02LogP2 : Rat := ((7948337432591629172121502130923756214140081 : Rat) / 1198989535527358870810749801299811140398844591281)
def q11EdgeS002G008082P02LogP3 : Rat := ((22408585534790711419222509134080910159973445807372117873040890729 : Rat) / 1312874125034418116510601182542193333073818815784649700976566470160489321)
def q11EdgeS002G008082P02LogP4 : Rat := ((63176067942337291213623037555883286504028504743646099224176701462907475184446290686561 : Rat) / 1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961)
def q11EdgeS002G008082P02LogP5 : Rat := ((178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049 : Rat) / 1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201)
def q11EdgeS002G008082P02LogP6 : Rat := ((502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441 : Rat) / 1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041)
theorem q11EdgeS002G008082P02LogH6_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 6 0 = q11EdgeS002G008082P02LogH6 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P02LogH5_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 5 1 = q11EdgeS002G008082P02LogH5 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2819279594611295230009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1094983806057130175862841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH6)) = q11EdgeS002G008082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 5 0 q11EdgeS002G008082P02LogH6 q11EdgeS002G008082P02LogH5 q11EdgeS002G008082P02LogH6_exact hBridge32
theorem q11EdgeS002G008082P02LogH4_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 4 2 = q11EdgeS002G008082P02LogH4 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH4 = N3.frac (12070195382979933591561332) (108403396799655887410421259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12044821866628431934491251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2819279594611295230009 : Int) * (1 : Int) * (12044821866628431934491251 : Int) = (2819279594611295230009 : Int) * 1094983806057130175862841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH5) = N3.frac (2819279594611295230009) (12044821866628431934491251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12044821866628431934491251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108403396799655887410421259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12044821866628431934491251 + (2819279594611295230009 : Int) * 9) * (108403396799655887410421259 : Int) = (12070195382979933591561332 : Int) * 9 * 12044821866628431934491251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH5)) = N3.frac (12070195382979933591561332) (108403396799655887410421259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108403396799655887410421259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108403396799655887410421259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12070195382979933591561332 : Int) * 108403396799655887410421259 = (12070195382979933591561332 : Int) * 108403396799655887410421259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH5)) = q11EdgeS002G008082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 4 1 q11EdgeS002G008082P02LogH5 q11EdgeS002G008082P02LogH4 q11EdgeS002G008082P02LogH5_exact hBridge32
theorem q11EdgeS002G008082P02LogH3_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 3 3 = q11EdgeS002G008082P02LogH3 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH3 = N3.frac (118938168806031975772107624304471512564830207420735) (830899748120459697471849612300769120296399301757733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P02LogH4 = N3.frac (12070195382979933591561332) (108403396799655887410421259) := rfl
  have hInt19 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108403396799655887410421259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118699964017208528210264230328681302899485614536819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2819279594611295230009 : Int) * (12070195382979933591561332 : Int) * (118699964017208528210264230328681302899485614536819 : Int) = (34029255546206794549056282255744237906370411988 : Int) * 1094983806057130175862841 * 108403396799655887410421259 := rfl
  have hBridge23 : ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH4) = N3.frac (34029255546206794549056282255744237906370411988) (118699964017208528210264230328681302899485614536819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118699964017208528210264230328681302899485614536819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (830899748120459697471849612300769120296399301757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118699964017208528210264230328681302899485614536819 + (34029255546206794549056282255744237906370411988 : Int) * 7) * (830899748120459697471849612300769120296399301757733 : Int) = (118938168806031975772107624304471512564830207420735 : Int) * 7 * 118699964017208528210264230328681302899485614536819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH4)) = N3.frac (118938168806031975772107624304471512564830207420735) (830899748120459697471849612300769120296399301757733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (830899748120459697471849612300769120296399301757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830899748120459697471849612300769120296399301757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118938168806031975772107624304471512564830207420735 : Int) * 830899748120459697471849612300769120296399301757733 = (118938168806031975772107624304471512564830207420735 : Int) * 830899748120459697471849612300769120296399301757733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH4)) = q11EdgeS002G008082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 3 2 q11EdgeS002G008082P02LogH4 q11EdgeS002G008082P02LogH3 q11EdgeS002G008082P02LogH4_exact hBridge32
theorem q11EdgeS002G008082P02LogH2_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 2 4 = q11EdgeS002G008082P02LogH2 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH2 = N3.frac (130214052630075450412165901361041164419946809103949300091787851531931897504) (649872691892036967672747585358385699871540313813401601983400402729442213895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P02LogH3 = N3.frac (118938168806031975772107624304471512564830207420735) (830899748120459697471849612300769120296399301757733) := rfl
  have hInt19 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (830899748120459697471849612300769120296399301757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129974538378407393534549517071677139974308062762680320396680080545888442779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2819279594611295230009 : Int) * (118938168806031975772107624304471512564830207420735 : Int) * (129974538378407393534549517071677139974308062762680320396680080545888442779 : Int) = (47902850333611375523276857872804889127749268253795939021554197208690945 : Int) * 1094983806057130175862841 * 830899748120459697471849612300769120296399301757733 := rfl
  have hBridge23 : ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH3) = N3.frac (47902850333611375523276857872804889127749268253795939021554197208690945) (129974538378407393534549517071677139974308062762680320396680080545888442779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129974538378407393534549517071677139974308062762680320396680080545888442779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649872691892036967672747585358385699871540313813401601983400402729442213895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129974538378407393534549517071677139974308062762680320396680080545888442779 + (47902850333611375523276857872804889127749268253795939021554197208690945 : Int) * 5) * (649872691892036967672747585358385699871540313813401601983400402729442213895 : Int) = (130214052630075450412165901361041164419946809103949300091787851531931897504 : Int) * 5 * 129974538378407393534549517071677139974308062762680320396680080545888442779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH3)) = N3.frac (130214052630075450412165901361041164419946809103949300091787851531931897504) (649872691892036967672747585358385699871540313813401601983400402729442213895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649872691892036967672747585358385699871540313813401601983400402729442213895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649872691892036967672747585358385699871540313813401601983400402729442213895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130214052630075450412165901361041164419946809103949300091787851531931897504 : Int) * 649872691892036967672747585358385699871540313813401601983400402729442213895 = (130214052630075450412165901361041164419946809103949300091787851531931897504 : Int) * 649872691892036967672747585358385699871540313813401601983400402729442213895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH3)) = q11EdgeS002G008082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 2 3 q11EdgeS002G008082P02LogH3 q11EdgeS002G008082P02LogH2 q11EdgeS002G008082P02LogH3_exact hBridge32
theorem q11EdgeS002G008082P02LogH1_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 1 5 = q11EdgeS002G008082P02LogH1 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH1 = N3.frac (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101) (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P02LogH2 = N3.frac (130214052630075450412165901361041164419946809103949300091787851531931897504) (649872691892036967672747585358385699871540313813401601983400402729442213895) := rfl
  have hInt19 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649872691892036967672747585358385699871540313813401601983400402729442213895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2819279594611295230009 : Int) * (130214052630075450412165901361041164419946809103949300091787851531931897504 : Int) * (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) = (367109821511612977280284218900529409967519350227986258298104119390961257544970985668831492997536 : Int) * 1094983806057130175862841 * 649872691892036967672747585358385699871540313813401601983400402729442213895 := rfl
  have hBridge23 : ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH2) = N3.frac (367109821511612977280284218900529409967519350227986258298104119390961257544970985668831492997536) (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 + (367109821511612977280284218900529409967519350227986258298104119390961257544970985668831492997536 : Int) * 3) * (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) = (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101 : Int) * 3 * 711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH2)) = N3.frac (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101) (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101 : Int) * 711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 = (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101 : Int) * 711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH2)) = q11EdgeS002G008082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 1 4 q11EdgeS002G008082P02LogH2 q11EdgeS002G008082P02LogH1 q11EdgeS002G008082P02LogH2_exact hBridge32
theorem q11EdgeS002G008082P02LogH0_exact : hsum (q11EdgeS002G008082P02LogY ^ 2) 0 6 = q11EdgeS002G008082P02LogH0 := by
  have hBridge1 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt2 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge6 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge8 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P02LogH0 = N3.frac (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404) (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P02LogH1 = N3.frac (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101) (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695) := rfl
  have hInt19 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2819279594611295230009 : Int) * (237567134361690053354364974188055705799096231333963423343916500312817190386803598516896641794456101 : Int) * (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) = (669768174256192638816940751119946188775080329339109844453507277138432598479542257032725615851932851796724718761848334909 : Int) * 1094983806057130175862841 * 711600073620535321131254069907465529167386135951206311256855188580278687387775882593683430904375695 := rfl
  have hBridge23 : ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH1) = N3.frac (669768174256192638816940751119946188775080329339109844453507277138432598479542257032725615851932851796724718761848334909) (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 + (669768174256192638816940751119946188775080329339109844453507277138432598479542257032725615851932851796724718761848334909 : Int) * 1) * (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) = (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404 : Int) * 1 * 779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH1)) = N3.frac (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404) (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404 : Int) * 779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 = (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404 : Int) * 779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P02LogY ^ 2) * q11EdgeS002G008082P02LogH1)) = q11EdgeS002G008082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 0 5 q11EdgeS002G008082P02LogH1 q11EdgeS002G008082P02LogH0 q11EdgeS002G008082P02LogH1_exact hBridge32
theorem q11EdgeS002G008082P02LogP0_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P02LogP0 := by
  have hBridge1 : q11EdgeS002G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P02LogP1_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P02LogP1 := by
  have hBridge1 : q11EdgeS002G008082P02LogP1 = N3.frac (2819279594611295230009) (1094983806057130175862841) := rfl
  have hBridge2 : q11EdgeS002G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt4 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge8 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge10 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2819279594611295230009 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1 * 1094983806057130175862841 := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogP0 * (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2819279594611295230009 : Int) * 1094983806057130175862841 = (2819279594611295230009 : Int) * 1094983806057130175862841 := rfl
  have hBridge19 : (q11EdgeS002G008082P02LogP0 * (q11EdgeS002G008082P02LogY ^ 2)) = q11EdgeS002G008082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 0 q11EdgeS002G008082P02LogP0 q11EdgeS002G008082P02LogP1 q11EdgeS002G008082P02LogP0_exact hBridge19
theorem q11EdgeS002G008082P02LogP2_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P02LogP2 := by
  have hBridge1 : q11EdgeS002G008082P02LogP2 = N3.frac (7948337432591629172121502130923756214140081) (1198989535527358870810749801299811140398844591281) := rfl
  have hBridge2 : q11EdgeS002G008082P02LogP1 = N3.frac (2819279594611295230009) (1094983806057130175862841) := rfl
  have hBridge3 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt4 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge8 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge10 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge9.trans hBridge8
  have hInt11 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1198989535527358870810749801299811140398844591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2819279594611295230009 : Int) * (2819279594611295230009 : Int) * (1198989535527358870810749801299811140398844591281 : Int) = (7948337432591629172121502130923756214140081 : Int) * 1094983806057130175862841 * 1094983806057130175862841 := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogP1 * (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (7948337432591629172121502130923756214140081) (1198989535527358870810749801299811140398844591281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1198989535527358870810749801299811140398844591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1198989535527358870810749801299811140398844591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7948337432591629172121502130923756214140081 : Int) * 1198989535527358870810749801299811140398844591281 = (7948337432591629172121502130923756214140081 : Int) * 1198989535527358870810749801299811140398844591281 := rfl
  have hBridge19 : (q11EdgeS002G008082P02LogP1 * (q11EdgeS002G008082P02LogY ^ 2)) = q11EdgeS002G008082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 1 q11EdgeS002G008082P02LogP1 q11EdgeS002G008082P02LogP2 q11EdgeS002G008082P02LogP1_exact hBridge19
theorem q11EdgeS002G008082P02LogP3_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P02LogP3 := by
  have hBridge1 : q11EdgeS002G008082P02LogP3 = N3.frac (22408585534790711419222509134080910159973445807372117873040890729) (1312874125034418116510601182542193333073818815784649700976566470160489321) := rfl
  have hBridge2 : q11EdgeS002G008082P02LogP2 = N3.frac (7948337432591629172121502130923756214140081) (1198989535527358870810749801299811140398844591281) := rfl
  have hBridge3 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt4 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge8 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge10 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge9.trans hBridge8
  have hInt11 : (1198989535527358870810749801299811140398844591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1312874125034418116510601182542193333073818815784649700976566470160489321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7948337432591629172121502130923756214140081 : Int) * (2819279594611295230009 : Int) * (1312874125034418116510601182542193333073818815784649700976566470160489321 : Int) = (22408585534790711419222509134080910159973445807372117873040890729 : Int) * 1198989535527358870810749801299811140398844591281 * 1094983806057130175862841 := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogP2 * (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (22408585534790711419222509134080910159973445807372117873040890729) (1312874125034418116510601182542193333073818815784649700976566470160489321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1312874125034418116510601182542193333073818815784649700976566470160489321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1312874125034418116510601182542193333073818815784649700976566470160489321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22408585534790711419222509134080910159973445807372117873040890729 : Int) * 1312874125034418116510601182542193333073818815784649700976566470160489321 = (22408585534790711419222509134080910159973445807372117873040890729 : Int) * 1312874125034418116510601182542193333073818815784649700976566470160489321 := rfl
  have hBridge19 : (q11EdgeS002G008082P02LogP2 * (q11EdgeS002G008082P02LogY ^ 2)) = q11EdgeS002G008082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 2 q11EdgeS002G008082P02LogP2 q11EdgeS002G008082P02LogP3 q11EdgeS002G008082P02LogP2_exact hBridge19
theorem q11EdgeS002G008082P02LogP4_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P02LogP4 := by
  have hBridge1 : q11EdgeS002G008082P02LogP4 = N3.frac (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561) (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961) := rfl
  have hBridge2 : q11EdgeS002G008082P02LogP3 = N3.frac (22408585534790711419222509134080910159973445807372117873040890729) (1312874125034418116510601182542193333073818815784649700976566470160489321) := rfl
  have hBridge3 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt4 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge8 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge10 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge9.trans hBridge8
  have hInt11 : (1312874125034418116510601182542193333073818815784649700976566470160489321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22408585534790711419222509134080910159973445807372117873040890729 : Int) * (2819279594611295230009 : Int) * (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 : Int) = (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561 : Int) * 1312874125034418116510601182542193333073818815784649700976566470160489321 * 1094983806057130175862841 := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogP3 * (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561) (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561 : Int) * 1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 = (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561 : Int) * 1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 := rfl
  have hBridge19 : (q11EdgeS002G008082P02LogP3 * (q11EdgeS002G008082P02LogY ^ 2)) = q11EdgeS002G008082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 3 q11EdgeS002G008082P02LogP3 q11EdgeS002G008082P02LogP4 q11EdgeS002G008082P02LogP3_exact hBridge19
theorem q11EdgeS002G008082P02LogP5_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P02LogP5 := by
  have hBridge1 : q11EdgeS002G008082P02LogP5 = N3.frac (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049) (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201) := rfl
  have hBridge2 : q11EdgeS002G008082P02LogP4 = N3.frac (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561) (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961) := rfl
  have hBridge3 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt4 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge8 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge10 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge9.trans hBridge8
  have hInt11 : (1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63176067942337291213623037555883286504028504743646099224176701462907475184446290686561 : Int) * (2819279594611295230009 : Int) * (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 : Int) = (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049 : Int) * 1437575906304111759861119333146395008418961890810517800518899370869249873510658348674107941220961 * 1094983806057130175862841 := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogP4 * (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049) (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049 : Int) * 1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 = (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049 : Int) * 1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 := rfl
  have hBridge19 : (q11EdgeS002G008082P02LogP4 * (q11EdgeS002G008082P02LogY ^ 2)) = q11EdgeS002G008082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 4 q11EdgeS002G008082P02LogP4 q11EdgeS002G008082P02LogP5 q11EdgeS002G008082P02LogP4_exact hBridge19
theorem q11EdgeS002G008082P02LogP6_exact : (q11EdgeS002G008082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P02LogP6 := by
  have hBridge1 : q11EdgeS002G008082P02LogP6 = N3.frac (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441) (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041) := rfl
  have hBridge2 : q11EdgeS002G008082P02LogP5 = N3.frac (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049) (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201) := rfl
  have hBridge3 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hInt4 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge8 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge10 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge9.trans hBridge8
  have hInt11 : (1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178110999217608322767678210371087093783408081032732599012780095691143725871997765346375232300782181020209049 : Int) * (2819279594611295230009 : Int) * (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 : Int) = (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441 : Int) * 1574122337380904652605423419460591379686861847750127587642494478658514556244397059649435973067724927636725185709210210201 * 1094983806057130175862841 := rfl
  have hBridge15 : (q11EdgeS002G008082P02LogP5 * (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441) (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441 : Int) * 1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 = (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441 : Int) * 1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 := rfl
  have hBridge19 : (q11EdgeS002G008082P02LogP5 * (q11EdgeS002G008082P02LogY ^ 2)) = q11EdgeS002G008082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02LogY ^ 2) 5 q11EdgeS002G008082P02LogP5 q11EdgeS002G008082P02LogP6 q11EdgeS002G008082P02LogP5_exact hBridge19
def q11EdgeS002G008082P02LogPositive : QI := ⟨((706284311997 : Rat) / 549755813888), ((353142155999 : Rat) / 274877906944)⟩
theorem q11EdgeS002G008082P02LogPositive_exact : logPos q11EdgeS002G008082P02LogArgument q11EdgeS002G008082P02LogK = q11EdgeS002G008082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P02LogArgument q11EdgeS002G008082P02LogK q11EdgeS002G008082P02LogDown q11EdgeS002G008082P02LogUp q11EdgeS002G008082P02LogY q11EdgeS002G008082P02LogH0 q11EdgeS002G008082P02LogP6 q11EdgeS002G008082P02LogPositive
    q11EdgeS002G008082P02LogDown_exact q11EdgeS002G008082P02LogUp_exact q11EdgeS002G008082P02LogY_exact q11EdgeS002G008082P02LogH0_exact q11EdgeS002G008082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02LogDown = N3.frac (496658925141) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G008082P02LogUp = N3.frac (993317850283) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P02LogY = N3.frac (-53096888747) (1046414739029) := rfl
  have hBridge7 : q11EdgeS002G008082P02LogH0 = N3.frac (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404) (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495) := rfl
  have hBridge8 : q11EdgeS002G008082P02LogP6 = N3.frac (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441) (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (496658925141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496658925140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1046414739029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046414739028 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53096888747 : Int) * 1 < (0 : Int) * 1046414739029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53096888746 rfl
  have hBridge16 : q11EdgeS002G008082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082P02LogY) = N3.frac (53096888747) (1046414739029) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53096888747) (1046414739029))
  have hInt18 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53096888747 : Int) * (779860325177803995678501533384112679133771694965652265727488274213103137939456086783503532284375772031975691644820902384404 : Int) * (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) = (-41408156924165101752313464697765137341277984018088858339620925915640166284807894661635664128585023133924047425873432892644846215901788 : Int) * 1046414739029 * 779190557003547803039684592632992732944996614636313155883034766935964705340976544526470806668523839180178966926059054049495 := rfl
  have hBridge22 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0) = N3.frac (-41408156924165101752313464697765137341277984018088858339620925915640166284807894661635664128585023133924047425873432892644846215901788) (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41408156924165101752313464697765137341277984018088858339620925915640166284807894661635664128585023133924047425873432892644846215901788 : Int) * (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) = (-82816313848330203504626929395530274682555968036177716679241851831280332569615789323271328257170046267848094851746865785289692431803576 : Int) * 1 * 815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) = N3.frac (-82816313848330203504626929395530274682555968036177716679241851831280332569615789323271328257170046267848094851746865785289692431803576) (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1803640697866035873399304377800326409541435112895708486648952055293724372459617339838195806742570994091974112728808654483199859425946613147114174754799489189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53096888747 : Int) * (502144705670031514097341479966785574180017832867981259378129053362718607798107889585836152352351330372816923077203470885718151441 : Int) * (1803640697866035873399304377800326409541435112895708486648952055293724372459617339838195806742570994091974112728808654483199859425946613147114174754799489189 : Int) = (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * 1046414739029 * 1723638468184888934197191768252232013201909214041425232105556880504397427954223238848629532554740456162369325629405095793425279389090562155041041 := rfl
  have hBridge32 : ((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) = N3.frac (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427) (1803640697866035873399304377800326409541435112895708486648952055293724372459617339838195806742570994091974112728808654483199859425946613147114174754799489189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1046414739029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53096888747 : Int) * (-53096888747 : Int) * (1094983806057130175862841 : Int) = (2819279594611295230009 : Int) * 1046414739029 * 1046414739029 := rfl
  have hBridge37 : (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) = N3.frac (2819279594611295230009) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082P02LogY ^ 2) = (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogY) := pow_two q11EdgeS002G008082P02LogY
  have hBridge39 : (q11EdgeS002G008082P02LogY ^ 2) = N3.frac (2819279594611295230009) (1094983806057130175862841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1094983806057130175862841 - (2819279594611295230009 : Int) * 1) * (1094983806057130175862841 : Int) = (1092164526462518880632832 : Int) * 1 * 1094983806057130175862841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2)) = N3.frac (1092164526462518880632832) (1094983806057130175862841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1803640697866035873399304377800326409541435112895708486648952055293724372459617339838195806742570994091974112728808654483199859425946613147114174754799489189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1094983806057130175862841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1798996823328918850620419761981169038031252526421618152149794470399986635515705657678976606931113743970108197996660099947158730082940390791459239140396105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1092164526462518880632832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * 1094983806057130175862841 * (1798996823328918850620419761981169038031252526421618152149794470399986635515705657678976606931113743970108197996660099947158730082940390791459239140396105728 : Int) = (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * 1803640697866035873399304377800326409541435112895708486648952055293724372459617339838195806742570994091974112728808654483199859425946613147114174754799489189 * (1092164526462518880632832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))) = N3.frac (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427) (1798996823328918850620419761981169038031252526421618152149794470399986635515705657678976606931113743970108197996660099947158730082940390791459239140396105728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1798996823328918850620419761981169038031252526421618152149794470399986635515705657678976606931113743970108197996660099947158730082940390791459239140396105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * (899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 : Int) = (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * 1 * 1798996823328918850620419761981169038031252526421618152149794470399986635515705657678976606931113743970108197996660099947158730082940390791459239140396105728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2)))) = N3.frac (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427) (899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G008082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G008082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((993317850283 : Int) * 549755813888 - (496658925141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G008082P02LogUp - q11EdgeS002G008082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993317850282 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (496658925141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (993317850282 : Int) = (1 : Int) * 1099511627776 * (496658925141 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082P02LogUp - q11EdgeS002G008082P02LogDown) / q11EdgeS002G008082P02LogDown) = N3.frac (1) (993317850282) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-82816313848330203504626929395530274682555968036177716679241851831280332569615789323271328257170046267848094851746865785289692431803576 : Int) * 899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 - (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * 815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355) * (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) = (-15074840032922154629513292401443262093970168549383167002763307092158608793059760401199116248304279915307755677643899139898047054674668523516937478529997948327 : Int) * 815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 * 899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) = N3.frac (-15074840032922154629513292401443262093970168549383167002763307092158608793059760401199116248304279915307755677643899139898047054674668523516937478529997948327) (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15074840032922154629513292401443262093970168549383167002763307092158608793059760401199116248304279915307755677643899139898047054674668523516937478529997948327 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560) * (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 : Int) = (18184198379038776356253020544330459761830412433682488554475315523152767142916553345242699668888602014908195211141688891688666121469253141496755761940029795969294963680088329 : Int) * 148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogK : Rat) * L2.lo)) = N3.frac (18184198379038776356253020544330459761830412433682488554475315523152767142916553345242699668888602014908195211141688891688666121469253141496755761940029795969294963680088329) (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-82816313848330203504626929395530274682555968036177716679241851831280332569615789323271328257170046267848094851746865785289692431803576 : Int) * 899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 + (26662321571856723396010502690264742887440922622267240867681468751408696155722861250442102088423340932662902197629129585501230238261274734427 : Int) * 815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355) * (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) = (-15074840032922145830947173688724541410504280762018014147258841743969122458175072436329384859760067269414066497941391361140321837061905308110958852309335587417 : Int) * 815356483360728622544897845930525266619892123115946112760065221691831345093732853300677147542430486084392138985446907382644916074240355 * 899498411664459425310209880990584519015626263210809076074897235199993317757852828839488303465556871985054098998330049973579365041470195395729619570198052864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) = N3.frac (-15074840032922145830947173688724541410504280762018014147258841743969122458175072436329384859760067269414066497941391361140321837061905308110958852309335587417) (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993317850282 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15074840032922145830947173688724541410504280762018014147258841743969122458175072436329384859760067269414066497941391361140321837061905308110958852309335587417 : Int) * 993317850282 + (1 : Int) * 148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560) * (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) = (-15074840032772730175240895390929918923467162779800025149634052659365269298836687138514973226288614511937829454311061874933090644010052470883459032244549237337 : Int) * 148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 * 993317850282 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogUp - q11EdgeS002G008082P02LogDown) / q11EdgeS002G008082P02LogDown)) = N3.frac (-15074840032772730175240895390929918923467162779800025149634052659365269298836687138514973226288614511937829454311061874933090644010052470883459032244549237337) (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15074840032772730175240895390929918923467162779800025149634052659365269298836687138514973226288614511937829454311061874933090644010052470883459032244549237337 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560) * (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 : Int) = (18184198379053026582709589404037587788874267626850178330362271842928625687202116752215598230068312101433822095933680224002206033057355956087663777834837027440413010865811191 : Int) * 148417237924635805176184630363446445637578333429783497552358043807998897430045716758515570071816883877533926334724458245640595231842582240295387229082678722560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogUp - q11EdgeS002G008082P02LogDown) / q11EdgeS002G008082P02LogDown)) + ((q11EdgeS002G008082P02LogK : Rat) * L2.hi)) = N3.frac (18184198379053026582709589404037587788874267626850178330362271842928625687202116752215598230068312101433822095933680224002206033057355956087663777834837027440413010865811191) (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412568623994 : Int) * 14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 ≤ (18184198379038776356253020544330459761830412433682488554475315523152767142916553345242699668888602014908195211141688891688666121469253141496755761940029795969294963680088329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10950802940289367586432234607123661049156567969492469861539993955009705157789502469519597801340203380803977095261736298691949939199171298312629622459005230972717938249826304 rfl
  have hInt115 : (18184198379038776356253020544330459761830412433682488554475315523152767142916553345242699668888602014908195211141688891688666121469253141496755761940029795969294963680088329 : Int) * 1099511627776 < ((1412568623994 : Int)+1) * 14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3203367851778713809306808663316101603963313987541021039678233794623978755445753416416716788333495414279443308669352935244416640986011486749720386418050769027282061750173695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogK : Rat) * L2.lo))) = N3.frac (1412568623994) 1099511627776 := root129_rdn_cert (1412568623994 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412568623996 : Int)-1) * 14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 < (18184198379053026582709589404037587788874267626850178330362271842928625687202116752215598230068312101433822095933680224002206033057355956087663777834837027440413010865811191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12464921835659933695109706981704471174274185227318956283286373700713625822586292303214643311224325022190965651873863259733634265510384599636259874126968422797237723087241215 rfl
  have hInt119 : (18184198379053026582709589404037587788874267626850178330362271842928625687202116752215598230068312101433822095933680224002206033057355956087663777834837027440413010865811191 : Int) * 1099511627776 ≤ (1412568623996 : Int) * 14154170792068081395739043270439762653119881957033490901218227749633683913235255885936314589673698795083420403931089233936366580185182785062350008877056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1689248956408147700629336288735291478845696729714534617931854048920058090648963582721671278449373772892454752057225974202732314674798185426090134750087577202762276912758784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogUp - q11EdgeS002G008082P02LogDown) / q11EdgeS002G008082P02LogDown)) + ((q11EdgeS002G008082P02LogK : Rat) * L2.hi))) = N3.frac (1412568623996) 1099511627776 := root129_rup_cert (1412568623996 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082P02LogPositive.lo = N3.frac (706284311997) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G008082P02LogPositive.hi = N3.frac (353142155999) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412568623994 : Int) * 549755813888 = (706284311997 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogK : Rat) * L2.lo))) = q11EdgeS002G008082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412568623996 : Int) * 274877906944 = (353142155999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082P02LogY * q11EdgeS002G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P02LogY) * q11EdgeS002G008082P02LogP6) / ((1 : Rat) - (q11EdgeS002G008082P02LogY ^ 2))))) + ((q11EdgeS002G008082P02LogUp - q11EdgeS002G008082P02LogDown) / q11EdgeS002G008082P02LogDown)) + ((q11EdgeS002G008082P02LogK : Rat) * L2.hi))) = q11EdgeS002G008082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082P02LogValue : QI := ⟨((706284311997 : Rat) / 549755813888), ((353142155999 : Rat) / 274877906944)⟩
theorem q11EdgeS002G008082P02LogValue_exact : logI q11EdgeS002G008082P02LogArgument = q11EdgeS002G008082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P02LogArgument q11EdgeS002G008082P02LogK q11EdgeS002G008082P02LogPositive q11EdgeS002G008082P02LogValue q11EdgeS002G008082P02LogK_exact q11EdgeS002G008082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02LogArgument = N3.frac (91178726847238344050564095803151268973898201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (91178726847238344050564095803151268973898201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91178726847238344050564095803151268973898200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P02LogPositive.lo = N3.frac (706284311997) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G008082P02LogPositive.hi = N3.frac (353142155999) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G008082P02LogValue.lo = N3.frac (706284311997) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G008082P02LogValue.hi = N3.frac (353142155999) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (706284311997 : Int) * 549755813888 = (706284311997 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G008082P02LogPositive.lo = q11EdgeS002G008082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (353142155999 : Int) * 274877906944 = (353142155999 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G008082P02LogPositive.hi = q11EdgeS002G008082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P02AtanMagnitude : Rat := ((9516974850264064544101 : Rat) / 778406414850000000000)
def q11EdgeS002G008082P02AtanReduced : Rat := ((778406414850000000000 : Rat) / 9516974850264064544101)
def q11EdgeS002G008082P02AtanRatio : Rat := ((778406414850000000000 : Rat) / 9516974850264064544101)
def q11EdgeS002G008082P02AtanDown : Rat := ((89930562781 : Rat) / 1099511627776)
def q11EdgeS002G008082P02AtanUp : Rat := ((44965281391 : Rat) / 549755813888)
def q11EdgeS002G008082P02AtanIndex : Nat := 0
theorem q11EdgeS002G008082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P02AtanArgument = q11EdgeS002G008082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P02AtanArgument = N3.frac (9516974850264064544101) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (9516974850264064544101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9516974850264064544101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P02AtanMagnitude = N3.frac (9516974850264064544101) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9516974850264064544101 : Int) * 778406414850000000000 = (9516974850264064544101 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P02AtanArgument = q11EdgeS002G008082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P02AtanMagnitude = q11EdgeS002G008082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P02AtanMagnitude = N3.frac (9516974850264064544101) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (9516974850264064544101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8738568435414064544100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (9516974850264064544101 : Int) = (778406414850000000000 : Int) * 1 * (9516974850264064544101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P02AtanMagnitude) = N3.frac (778406414850000000000) (9516974850264064544101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P02AtanReduced = N3.frac (778406414850000000000) (9516974850264064544101) := rfl
  have hInt14 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 9516974850264064544101 = (778406414850000000000 : Int) * 9516974850264064544101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P02AtanMagnitude) = q11EdgeS002G008082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P02AtanIndex_exact : atIdx q11EdgeS002G008082P02AtanReduced = q11EdgeS002G008082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P02AtanReduced = N3.frac (778406414850000000000) (9516974850264064544101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9516974850264064544101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9516974850264064544100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (778406414850000000000 : Int) * 8 < (1 : Int) * 9516974850264064544101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3289723531464064544100 rfl
  have hBridge13 : q11EdgeS002G008082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P02AtanIndex]
theorem q11EdgeS002G008082P02AtanRatio_exact : (q11EdgeS002G008082P02AtanReduced - (q11EdgeS002G008082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P02AtanReduced * ((q11EdgeS002G008082P02AtanIndex : Rat) / 4)) = q11EdgeS002G008082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P02AtanReduced = N3.frac (778406414850000000000) (9516974850264064544101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 1 - (0 : Int) * 9516974850264064544101) * (9516974850264064544101 : Int) = (778406414850000000000 : Int) * 9516974850264064544101 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P02AtanReduced - ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (778406414850000000000) (9516974850264064544101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9516974850264064544101 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P02AtanReduced * ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P02AtanReduced * ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (778406414850000000000 : Int) * 1 * (9516974850264064544101 : Int) = (778406414850000000000 : Int) * 9516974850264064544101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P02AtanReduced - ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P02AtanReduced * ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (778406414850000000000) (9516974850264064544101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P02AtanRatio = N3.frac (778406414850000000000) (9516974850264064544101) := rfl
  have hInt35 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9516974850264064544101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (778406414850000000000 : Int) * 9516974850264064544101 = (778406414850000000000 : Int) * 9516974850264064544101 := rfl
  have hBridge38 : ((q11EdgeS002G008082P02AtanReduced - ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P02AtanReduced * ((q11EdgeS002G008082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P02AtanDown_exact : rdn q11EdgeS002G008082P02AtanRatio = q11EdgeS002G008082P02AtanDown := by
  have hBridge1 : q11EdgeS002G008082P02AtanRatio = N3.frac (778406414850000000000) (9516974850264064544101) := rfl
  have hInt2 : 0 < (9516974850264064544101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89930562781 : Int) * 9516974850264064544101 ≤ (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133307962088876295119 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 < ((89930562781 : Int)+1) * 9516974850264064544101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3383666888175188248981 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P02AtanRatio) = N3.frac (89930562781) 1099511627776 := root129_rdn_cert (89930562781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89930562781 : Int) * 1099511627776 = (89930562781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P02AtanRatio) = q11EdgeS002G008082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P02AtanUp_exact : rup q11EdgeS002G008082P02AtanRatio = q11EdgeS002G008082P02AtanUp := by
  have hBridge1 : q11EdgeS002G008082P02AtanRatio = N3.frac (778406414850000000000) (9516974850264064544101) := rfl
  have hInt2 : 0 < (9516974850264064544101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89930562782 : Int)-1) * 9516974850264064544101 < (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133307962088876295118 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 ≤ (89930562782 : Int) * 9516974850264064544101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3383666888175188248982 rfl
  have hBridge5 : (rup q11EdgeS002G008082P02AtanRatio) = N3.frac (89930562782) 1099511627776 := root129_rup_cert (89930562782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P02AtanUp = N3.frac (44965281391) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89930562782 : Int) * 549755813888 = (44965281391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P02AtanRatio) = q11EdgeS002G008082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P02AtanH0 : Rat := ((8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G008082P02AtanH1 : Rat := ((2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G008082P02AtanH2 : Rat := ((1218604440211254479812618427615733898914577688281427836732093601108824184893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G008082P02AtanH3 : Rat := ((143939938771859082850290516661098300521681528932975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G008082P02AtanH4 : Rat := ((13225396460661954479682287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P02AtanP1 : Rat := ((8087506122107382453961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082P02AtanP2 : Rat := ((65407755275124391391621472289902686284589521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082P02AtanP3 : Rat := ((528985621220869954960786156498400271580172697799672722382565542681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082P02AtanP4 : Rat := ((4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082P02AtanP5 : Rat := ((34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082P02AtanP6 : Rat := ((279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082P02AtanH6_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 6 0 = q11EdgeS002G008082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P02AtanH5_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 5 1 = q11EdgeS002G008082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8087506122107382453961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH6)) = q11EdgeS002G008082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P02AtanDown ^ 2) 5 0 q11EdgeS002G008082P02AtanH6 q11EdgeS002G008082P02AtanH5 q11EdgeS002G008082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04d55b7cb01ee947 : q11EdgeS002G008082P02AtanH4 = N3.frac (13225396460661954479682287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanH4_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 4 2 = q11EdgeS002G008082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH4 = N3.frac (13225396460661954479682287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04d55b7cb01ee947
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8087506122107382453961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8087506122107382453961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH5) = N3.frac (-8087506122107382453961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8087506122107382453961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13225396460661954479682287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH5)) = N3.frac (13225396460661954479682287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13225396460661954479682287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13225396460661954479682287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH5)) = q11EdgeS002G008082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P02AtanDown ^ 2) 4 1 q11EdgeS002G008082P02AtanH5 q11EdgeS002G008082P02AtanH4 q11EdgeS002G008082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f562401582ec853f : q11EdgeS002G008082P02AtanH3 = N3.frac (143939938771859082850290516661098300521681528932975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanH3_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 3 3 = q11EdgeS002G008082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH3 = N3.frac (143939938771859082850290516661098300521681528932975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f562401582ec853f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P02AtanH4 = N3.frac (13225396460661954479682287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04d55b7cb01ee947
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8087506122107382453961 : Int) * (13225396460661954479682287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-106960474842900864553468825401959774893684688807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH4) = N3.frac (-106960474842900864553468825401959774893684688807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-106960474842900864553468825401959774893684688807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143939938771859082850290516661098300521681528932975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH4)) = N3.frac (143939938771859082850290516661098300521681528932975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143939938771859082850290516661098300521681528932975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143939938771859082850290516661098300521681528932975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH4)) = q11EdgeS002G008082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P02AtanDown ^ 2) 3 2 q11EdgeS002G008082P02AtanH4 q11EdgeS002G008082P02AtanH3 q11EdgeS002G008082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb373f4959533f62 : q11EdgeS002G008082P02AtanH2 = N3.frac (1218604440211254479812618427615733898914577688281427836732093601108824184893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanH2_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 2 4 = q11EdgeS002G008082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH2 = N3.frac (1218604440211254479812618427615733898914577688281427836732093601108824184893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb373f4959533f62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P02AtanH3 = N3.frac (143939938771859082850290516661098300521681528932975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f562401582ec853f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8087506122107382453961 : Int) * (143939938771859082850290516661098300521681528932975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1164115136033172117721348079821726510773730450675220249235899277392263975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH3) = N3.frac (-1164115136033172117721348079821726510773730450675220249235899277392263975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1164115136033172117721348079821726510773730450675220249235899277392263975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218604440211254479812618427615733898914577688281427836732093601108824184893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH3)) = N3.frac (1218604440211254479812618427615733898914577688281427836732093601108824184893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218604440211254479812618427615733898914577688281427836732093601108824184893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218604440211254479812618427615733898914577688281427836732093601108824184893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH3)) = q11EdgeS002G008082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P02AtanDown ^ 2) 2 3 q11EdgeS002G008082P02AtanH3 q11EdgeS002G008082P02AtanH2 q11EdgeS002G008082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72ac4e0586341a5e : q11EdgeS002G008082P02AtanH1 = N3.frac (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanH1_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 1 5 = q11EdgeS002G008082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH1 = N3.frac (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72ac4e0586341a5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P02AtanH2 = N3.frac (1218604440211254479812618427615733898914577688281427836732093601108824184893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb373f4959533f62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8087506122107382453961 : Int) * (1218604440211254479812618427615733898914577688281427836732093601108824184893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9855470870635760313982132157484795273204882965420076954955661706733869449356008426531115924211173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH2) = N3.frac (-9855470870635760313982132157484795273204882965420076954955661706733869449356008426531115924211173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9855470870635760313982132157484795273204882965420076954955661706733869449356008426531115924211173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH2)) = N3.frac (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH2)) = q11EdgeS002G008082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P02AtanDown ^ 2) 1 4 q11EdgeS002G008082P02AtanH2 q11EdgeS002G008082P02AtanH1 q11EdgeS002G008082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a99b898178832ca : q11EdgeS002G008082P02AtanH0 = N3.frac (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanH0_exact : hsum (-q11EdgeS002G008082P02AtanDown ^ 2) 0 6 = q11EdgeS002G008082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge8 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (-8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P02AtanH0 = N3.frac (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a99b898178832ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P02AtanH1 = N3.frac (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72ac4e0586341a5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8087506122107382453961 : Int) * (2457209555618015384852267938468347897092918840356513872333877395327929913827283826849990094487534107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19872697324361460110461583823913171279653820873147758128191852722434397796689510430749875867649689500020916725133344747827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH1) = N3.frac (-19872697324361460110461583823913171279653820873147758128191852722434397796689510430749875867649689500020916725133344747827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19872697324361460110461583823913171279653820873147758128191852722434397796689510430749875867649689500020916725133344747827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH1)) = N3.frac (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P02AtanDown ^ 2)) * q11EdgeS002G008082P02AtanH1)) = q11EdgeS002G008082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P02AtanDown ^ 2) 0 5 q11EdgeS002G008082P02AtanH1 q11EdgeS002G008082P02AtanH0 q11EdgeS002G008082P02AtanH1_exact hBridge33
theorem q11EdgeS002G008082P02AtanP0_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a880cc3d1d9997f : q11EdgeS002G008082P02AtanP1 = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanP1_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP1 = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a880cc3d1d9997f
  have hBridge2 : q11EdgeS002G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge10 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8087506122107382453961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02AtanP0 * (q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8087506122107382453961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8087506122107382453961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P02AtanP0 * (q11EdgeS002G008082P02AtanDown ^ 2)) = q11EdgeS002G008082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02AtanDown ^ 2) 0 q11EdgeS002G008082P02AtanP0 q11EdgeS002G008082P02AtanP1 q11EdgeS002G008082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_04ae6d12f6077349 : q11EdgeS002G008082P02AtanP2 = N3.frac (65407755275124391391621472289902686284589521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanP2_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP2 = N3.frac (65407755275124391391621472289902686284589521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04ae6d12f6077349
  have hBridge2 : q11EdgeS002G008082P02AtanP1 = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a880cc3d1d9997f
  have hBridge3 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge10 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8087506122107382453961 : Int) * (8087506122107382453961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (65407755275124391391621472289902686284589521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02AtanP1 * (q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (65407755275124391391621472289902686284589521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65407755275124391391621472289902686284589521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (65407755275124391391621472289902686284589521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P02AtanP1 * (q11EdgeS002G008082P02AtanDown ^ 2)) = q11EdgeS002G008082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02AtanDown ^ 2) 1 q11EdgeS002G008082P02AtanP1 q11EdgeS002G008082P02AtanP2 q11EdgeS002G008082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51e4a46c392ef68d : q11EdgeS002G008082P02AtanP3 = N3.frac (528985621220869954960786156498400271580172697799672722382565542681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanP3_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP3 = N3.frac (528985621220869954960786156498400271580172697799672722382565542681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51e4a46c392ef68d
  have hBridge2 : q11EdgeS002G008082P02AtanP2 = N3.frac (65407755275124391391621472289902686284589521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04ae6d12f6077349
  have hBridge3 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge10 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65407755275124391391621472289902686284589521 : Int) * (8087506122107382453961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (528985621220869954960786156498400271580172697799672722382565542681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02AtanP2 * (q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (528985621220869954960786156498400271580172697799672722382565542681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528985621220869954960786156498400271580172697799672722382565542681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (528985621220869954960786156498400271580172697799672722382565542681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P02AtanP2 * (q11EdgeS002G008082P02AtanDown ^ 2)) = q11EdgeS002G008082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02AtanDown ^ 2) 2 q11EdgeS002G008082P02AtanP2 q11EdgeS002G008082P02AtanP3 q11EdgeS002G008082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_19ad11a47d573cf8 : q11EdgeS002G008082P02AtanP4 = N3.frac (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanP4_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP4 = N3.frac (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19ad11a47d573cf8
  have hBridge2 : q11EdgeS002G008082P02AtanP3 = N3.frac (528985621220869954960786156498400271580172697799672722382565542681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51e4a46c392ef68d
  have hBridge3 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge10 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528985621220869954960786156498400271580172697799672722382565542681 : Int) * (8087506122107382453961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02AtanP3 * (q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P02AtanP3 * (q11EdgeS002G008082P02AtanDown ^ 2)) = q11EdgeS002G008082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02AtanDown ^ 2) 3 q11EdgeS002G008082P02AtanP3 q11EdgeS002G008082P02AtanP4 q11EdgeS002G008082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b25401f0c5ca323 : q11EdgeS002G008082P02AtanP5 = N3.frac (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanP5_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP5 = N3.frac (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b25401f0c5ca323
  have hBridge2 : q11EdgeS002G008082P02AtanP4 = N3.frac (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19ad11a47d573cf8
  have hBridge3 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge10 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4278174450130562649028003363164607042621664915405216863307307774610953171698007463009441 : Int) * (8087506122107382453961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02AtanP4 * (q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P02AtanP4 * (q11EdgeS002G008082P02AtanDown ^ 2)) = q11EdgeS002G008082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02AtanDown ^ 2) 4 q11EdgeS002G008082P02AtanP4 q11EdgeS002G008082P02AtanP5 q11EdgeS002G008082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15ca109f39f2d82c : q11EdgeS002G008082P02AtanP6 = N3.frac (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanP6_exact : (q11EdgeS002G008082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P02AtanP6 = N3.frac (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15ca109f39f2d82c
  have hBridge2 : q11EdgeS002G008082P02AtanP5 = N3.frac (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b25401f0c5ca323
  have hBridge3 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89930562781 : Int) * (89930562781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8087506122107382453961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P02AtanDown ^ 2) = (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanDown) := pow_two q11EdgeS002G008082P02AtanDown
  have hBridge10 : (q11EdgeS002G008082P02AtanDown ^ 2) = N3.frac (8087506122107382453961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34599762056874309994246786183128624523471806512191280790255158453987597751664970535936730845889847708690845801 : Int) * (8087506122107382453961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P02AtanP5 * (q11EdgeS002G008082P02AtanDown ^ 2)) = N3.frac (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P02AtanP5 * (q11EdgeS002G008082P02AtanDown ^ 2)) = q11EdgeS002G008082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P02AtanDown ^ 2) 5 q11EdgeS002G008082P02AtanP5 q11EdgeS002G008082P02AtanP6 q11EdgeS002G008082P02AtanP5_exact hBridge19
def q11EdgeS002G008082P02AtanSeries : QI := ⟨((12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Rat) / (45045 * 2 ^ 520)), ((12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G008082P02AtanShifted : QI := ⟨((12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Rat) / (45045 * 2 ^ 520)), ((12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G008082P02AtanPositive : QI := ⟨((4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G008082P02AtanValue : QI := ⟨((1637378002283 : Rat) / 1099511627776), ((1637378002285 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_39b668f54f8669e3 : q11EdgeS002G008082P02AtanSeries.lo = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c19eff599b7269ee : q11EdgeS002G008082P02AtanSeries.hi = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanSeries_exact : atser q11EdgeS002G008082P02AtanRatio = q11EdgeS002G008082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P02AtanRatio q11EdgeS002G008082P02AtanDown q11EdgeS002G008082P02AtanUp q11EdgeS002G008082P02AtanH0 q11EdgeS002G008082P02AtanP6 q11EdgeS002G008082P02AtanSeries
    q11EdgeS002G008082P02AtanDown_exact q11EdgeS002G008082P02AtanUp_exact q11EdgeS002G008082P02AtanH0_exact q11EdgeS002G008082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02AtanDown = N3.frac (89930562781) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P02AtanUp = N3.frac (44965281391) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P02AtanH0 = N3.frac (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a99b898178832ca
  have hBridge7 : q11EdgeS002G008082P02AtanP6 = N3.frac (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15ca109f39f2d82c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89930562781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89930562781 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (89930562781 : Int) * (8927623130246776803047298347166522973272776751280111713830042817690909612491665228960971273248027896425383574160436719800013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (802866172399765501309339536122296527709386234669193308597286171580270484359178081712309366487569278523922322998041323796352774861116153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanH0) = N3.frac (802866172399765501309339536122296527709386234669193308597286171580270484359178081712309366487569278523922322998041323796352774861116153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89930562781 : Int) * (279825787458429701619130528291398611639199588299579417852886472133389950378791968054771082530472029377752503178601289810808032667761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) = N3.frac (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) / (13 : Rat)) = N3.frac (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((802866172399765501309339536122296527709386234669193308597286171580270484359178081712309366487569278523922322998041323796352774861116153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanH0) - ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) / (13 : Rat))) = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((802866172399765501309339536122296527709386234669193308597286171580270484359178081712309366487569278523922322998041323796352774861116153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25164890546773074709134315325143319506315275896164679873114439104257431938894425814088137284089947183520447851783105349098447394167179525203341 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12617873391620293997604615662740740574312826585061470273854000992753431173858309001815099303775457762703591101666836767233993273532389402158943818975080201568629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanH0) + ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) / (13 : Rat))) = N3.frac (12617873391620293997604615662740740574312826585061470273854000992753431173858309001815099303775457762703591101666836767233993273532389402158943818975080201568629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44965281391 : Int) * 1099511627776 - (89930562781 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082P02AtanUp - q11EdgeS002G008082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12617873391620293997604615662740740574312826585061470273854000992753431173858309001815099303775457762703591101666836767233993273532389402158943818975080201568629 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanH0) + ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P02AtanUp - q11EdgeS002G008082P02AtanDown)) = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P02AtanSeries.lo = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39b668f54f8669e3
  have hBridge52 : q11EdgeS002G008082P02AtanSeries.hi = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c19eff599b7269ee
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanH0) - ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) / (13 : Rat))) = q11EdgeS002G008082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanH0) + ((q11EdgeS002G008082P02AtanDown * q11EdgeS002G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P02AtanUp - q11EdgeS002G008082P02AtanDown)) = q11EdgeS002G008082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b931c5b6da34466e : q11EdgeS002G008082P02AtanShifted.lo = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b0e0a12f3d60f0e : q11EdgeS002G008082P02AtanShifted.hi = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanShifted_exact : atanS q11EdgeS002G008082P02AtanReduced = q11EdgeS002G008082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P02AtanReduced q11EdgeS002G008082P02AtanRatio q11EdgeS002G008082P02AtanIndex q11EdgeS002G008082P02AtanSeries q11EdgeS002G008082P02AtanShifted
    q11EdgeS002G008082P02AtanIndex_exact q11EdgeS002G008082P02AtanRatio_exact q11EdgeS002G008082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02AtanSeries.lo = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39b668f54f8669e3
  have hBridge5 : q11EdgeS002G008082P02AtanSeries.hi = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c19eff599b7269ee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P02AtanSeries.lo) = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P02AtanSeries.hi) = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P02AtanShifted.lo = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b931c5b6da34466e
  have hBridge17 : q11EdgeS002G008082P02AtanShifted.hi = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b0e0a12f3d60f0e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P02AtanSeries.lo) = q11EdgeS002G008082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P02AtanSeries.hi) = q11EdgeS002G008082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ffe82bc099ad05ed : q11EdgeS002G008082P02AtanPositive.lo = N3.frac (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d08e5dce51d45f6f : q11EdgeS002G008082P02AtanPositive.hi = N3.frac (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P02AtanPositive_exact : atanP q11EdgeS002G008082P02AtanMagnitude = q11EdgeS002G008082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P02AtanMagnitude q11EdgeS002G008082P02AtanReduced q11EdgeS002G008082P02AtanShifted q11EdgeS002G008082P02AtanPositive
    q11EdgeS002G008082P02AtanReduced_exact q11EdgeS002G008082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02AtanMagnitude = N3.frac (9516974850264064544101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (9516974850264064544101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8738568435414064544100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P02AtanShifted.lo = N3.frac (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b931c5b6da34466e
  have hBridge24 : q11EdgeS002G008082P02AtanShifted.hi = N3.frac (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b0e0a12f3d60f0e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12617873391760913161053599532803324621528859761303915877190344618243881899104633871790235646133776951116086097507731171346357034860714856223417359786702042546549 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P02AtanShifted.hi) = N3.frac (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12617873391620119604913126525333006273507623341857291508992040571521910490795316497811762765404566131912212358332854970530380416612320149918502240420970542415499 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P02AtanShifted.lo) = N3.frac (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P02AtanPositive.lo = N3.frac (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffe82bc099ad05ed
  have hBridge46 : q11EdgeS002G008082P02AtanPositive.hi = N3.frac (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d08e5dce51d45f6f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P02AtanShifted.hi) = q11EdgeS002G008082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P02AtanShifted.lo) = q11EdgeS002G008082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P02AtanValue_exact : atanI q11EdgeS002G008082P02AtanArgument = q11EdgeS002G008082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P02AtanArgument q11EdgeS002G008082P02AtanMagnitude q11EdgeS002G008082P02AtanPositive q11EdgeS002G008082P02AtanValue
    q11EdgeS002G008082P02AtanMagnitude_exact q11EdgeS002G008082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02AtanArgument = N3.frac (9516974850264064544101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (9516974850264064544101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9516974850264064544101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P02AtanPositive.lo = N3.frac (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffe82bc099ad05ed
  have hBridge10 : q11EdgeS002G008082P02AtanPositive.hi = N3.frac (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d08e5dce51d45f6f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637378002283 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1198853256974718911626997839884110015799379598168779798051059695367932039151056427477482034393821762271660099382660315307187880963283166920393234874723088320112748749737951232 rfl
  have hInt13 : (4391607760064335386798472518663836591762609666094034621170941310720191576987440935689296345825572850105454450558996522748883210438505660257579328313365543254002369536028811807 : Int) * 1099511627776 < ((1637378002283 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1750144341678915299067884757987874060432593221111417270794437498149874898029914879016855991782585292905573714347858552665015945458904983681350435630545750079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P02AtanPositive.lo) = N3.frac (1637378002283) 1099511627776 := root129_rdn_cert (1637378002283 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637378002285 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1202510553004422936571908369002502501017882875669520546629107109679023378171126614361176976849531922119107121413866410022514503374741847957054292357083031225878453218101428223 rfl
  have hInt17 : (4391607760067020810781350918207060480818808467576868059317113993090555945211103338610515310640132392978332057651069281459522351504388683413375770712187366196400316709355937249 : Int) * 1099511627776 ≤ (1637378002285 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1746487045649211274122974228869481575214089943610676522216390083838783559009844692133161049326875133058126692316652457949689323047446302644689378148185807174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G008082P02AtanPositive.hi) = N3.frac (1637378002285) 1099511627776 := root129_rup_cert (1637378002285 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P02AtanValue.lo = N3.frac (1637378002283) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082P02AtanValue.hi = N3.frac (1637378002285) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637378002283 : Int) * 1099511627776 = (1637378002283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P02AtanPositive.lo) = q11EdgeS002G008082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637378002285 : Int) * 1099511627776 = (1637378002285 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P02AtanPositive.hi) = q11EdgeS002G008082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P02 : EV := ⟨⟨((-122821801077 : Rat) / 274877906944), ((-491287204305 : Rat) / 1099511627776)⟩, ⟨((706284311997 : Rat) / 1099511627776), ((353142155999 : Rat) / 549755813888)⟩, ⟨((1637378002283 : Rat) / 1099511627776), ((1637378002285 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P02AtU_exact : edge q11EdgeS002G008082P02U q11EdgeS002G008082Y = q11EdgeS002G008082P02 := by
  refine q11Edge082_exact q11EdgeS002G008082P02U q11EdgeS002G008082Y q11EdgeS002G008082P02LogArgument q11EdgeS002G008082P02AtanArgument q11EdgeS002G008082P02LogValue q11EdgeS002G008082P02AtanValue q11EdgeS002G008082P02
    q11EdgeS002G008082P02LogArgument_exact q11EdgeS002G008082P02AtanArgument_exact q11EdgeS002G008082P02LogValue_exact q11EdgeS002G008082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P02U = N3.frac (9516974850264064544101) (5023108504669233245000) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (5023108504669233245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023108504669233244999 rfl
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (9516974850264064544101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9516974850264064544101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P02LogValue.lo = N3.frac (706284311997) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G008082P02LogValue.hi = N3.frac (353142155999) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (706284311997 : Int) * (1099511627776 : Int) = (706284311997 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) = N3.frac (706284311997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (353142155999 : Int) * (549755813888 : Int) = (353142155999 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) = N3.frac (353142155999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P02AtanValue.lo = N3.frac (1637378002283) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082P02AtanValue.hi = N3.frac (1637378002285) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((706284311997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-393227315779 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) - (1 : Rat)) = N3.frac (-393227315779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9516974850264064544101 : Int) * (-393227315779 : Int) * (5522966208464337941675764613120000 : Int) = (-3742334474705588550019241598669679 : Int) * 5023108504669233245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3742334474705588550019241598669679) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1637378002283 : Int) * (8629634700725528033868382208 : Int) = (1991477407049008039222734375 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.lo) = N3.frac (1991477407049008039222734375) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3742334474705588550019241598669679 : Int) * 8629634700725528033868382208 + (1991477407049008039222734375 : Int) * 5522966208464337941675764613120000) * (5522966208464337941675764613120000 : Int) = (-2467788934194223404916691598669679 : Int) * 5522966208464337941675764613120000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.lo)) = N3.frac (-2467788934194223404916691598669679) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((353142155999 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-196613657889 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) - (1 : Rat)) = N3.frac (-196613657889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9516974850264064544101 : Int) * (-196613657889 : Int) * (2761483104232168970837882306560000 : Int) = (-1871167237348035787584488767062789 : Int) * 5023108504669233245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1871167237348035787584488767062789) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1637378002285 : Int) * (8629634700725528033868382208 : Int) = (1991477407051440559269140625 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.hi) = N3.frac (1991477407051440559269140625) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1871167237348035787584488767062789 : Int) * 8629634700725528033868382208 + (1991477407051440559269140625 : Int) * 2761483104232168970837882306560000) * (2761483104232168970837882306560000 : Int) = (-1233894467091574808618363767062789 : Int) * 2761483104232168970837882306560000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.hi)) = N3.frac (-1233894467091574808618363767062789) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5522966208464337941675764613120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-491287204308 : Int) * 5522966208464337941675764613120000 ≤ (-2467788934194223404916691598669679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508590407868816052119543895556096 rfl
  have hInt80 : (-2467788934194223404916691598669679 : Int) * 1099511627776 < ((-491287204308 : Int)+1) * 5522966208464337941675764613120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5014375800595521889556220717563903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.lo))) = N3.frac (-491287204308) 1099511627776 := root129_rdn_cert (-491287204308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2761483104232168970837882306560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-491287204305 : Int)-1) * 2761483104232168970837882306560000 < (-1233894467091574808618363767062789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819208154291621658418816258932735 rfl
  have hInt84 : (-1233894467091574808618363767062789 : Int) * 1099511627776 ≤ (-491287204305 : Int) * 2761483104232168970837882306560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1942274949940547312419066047627264 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.hi))) = N3.frac (-491287204305) 1099511627776 := root129_rup_cert (-491287204305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P02.g.lo = N3.frac (-122821801077) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-491287204308 : Int) * 274877906944 = (-122821801077 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.lo))) = q11EdgeS002G008082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P02.g.hi = N3.frac (-491287204305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-491287204305 : Int) * 1099511627776 = (-491287204305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P02AtanValue.hi))) = q11EdgeS002G008082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P02.l.lo = N3.frac (706284311997) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (706284311997 : Int) * 1099511627776 = (706284311997 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.lo) = q11EdgeS002G008082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P02.l.hi = N3.frac (353142155999) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (353142155999 : Int) * 549755813888 = (353142155999 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P02LogValue.hi) = q11EdgeS002G008082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P02.a.lo = N3.frac (1637378002283) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637378002283 : Int) * 1099511627776 = (1637378002283 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082P02AtanValue.lo = q11EdgeS002G008082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P02.a.hi = N3.frac (1637378002285) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637378002285 : Int) * 1099511627776 = (1637378002285 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P02AtanValue.hi = q11EdgeS002G008082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P02_exact : edge (q11EdgeS002G008082X - pinnedEdge 2) q11EdgeS002G008082Y = q11EdgeS002G008082P02 := by
  rw [q11EdgeS002G008082P02U_exact]
  exact q11EdgeS002G008082P02AtU_exact

end Li2Lean.P0.Q11Data
end
