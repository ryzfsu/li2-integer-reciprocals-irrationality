/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082P07U : Rat := ((7934445679867132483 : Rat) / 6308268757946100625)
def q11EdgeS003G005082P07LogArgument : Rat := ((64865223206419366504737325657073745289 : Rat) / 39794254722478839077226452642625390625)
def q11EdgeS003G005082P07AtanArgument : Rat := ((7934445679867132483 : Rat) / 1381953313125000000)
theorem q11EdgeS003G005082P07U_exact : q11EdgeS003G005082X - pinnedEdge 7 = q11EdgeS003G005082P07U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (36 : Int) * 50466150063568805000) * (6308268757946100625 : Int) = (7934445679867132483 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 7) = N3.frac (7934445679867132483) (6308268757946100625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P07U = N3.frac (7934445679867132483) (6308268757946100625) := rfl
  have hInt9 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7934445679867132483 : Int) * 6308268757946100625 = (7934445679867132483 : Int) * 6308268757946100625 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 7) = q11EdgeS003G005082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P07LogArgument_exact : q11EdgeS003G005082P07U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P07LogArgument := by
  have hBridge1 : q11EdgeS003G005082P07U = N3.frac (7934445679867132483) (6308268757946100625) := rfl
  have hInt2 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7934445679867132483 : Int) * (7934445679867132483 : Int) * (39794254722478839077226452642625390625 : Int) = (62955428246762202207471700657073745289 : Int) * 6308268757946100625 * 6308268757946100625 := rfl
  have hBridge6 : (q11EdgeS003G005082P07U * q11EdgeS003G005082P07U) = N3.frac (62955428246762202207471700657073745289) (39794254722478839077226452642625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07U ^ 2) = (q11EdgeS003G005082P07U * q11EdgeS003G005082P07U) := pow_two q11EdgeS003G005082P07U
  have hBridge8 : (q11EdgeS003G005082P07U ^ 2) = N3.frac (62955428246762202207471700657073745289) (39794254722478839077226452642625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((62955428246762202207471700657073745289 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 39794254722478839077226452642625390625) * (39794254722478839077226452642625390625 : Int) = (64865223206419366504737325657073745289 : Int) * 39794254722478839077226452642625390625 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P07U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (64865223206419366504737325657073745289) (39794254722478839077226452642625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P07LogArgument = N3.frac (64865223206419366504737325657073745289) (39794254722478839077226452642625390625) := rfl
  have hInt23 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64865223206419366504737325657073745289 : Int) * 39794254722478839077226452642625390625 = (64865223206419366504737325657073745289 : Int) * 39794254722478839077226452642625390625 := rfl
  have hBridge26 : ((q11EdgeS003G005082P07U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P07AtanArgument_exact : q11EdgeS003G005082P07U / q11EdgeS003G005082Y = q11EdgeS003G005082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P07U = N3.frac (7934445679867132483) (6308268757946100625) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1381953313125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7934445679867132483 : Int) * 10093230012713761 * (1381953313125000000 : Int) = (7934445679867132483 : Int) * 6308268757946100625 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P07U / q11EdgeS003G005082Y) = N3.frac (7934445679867132483) (1381953313125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P07AtanArgument = N3.frac (7934445679867132483) (1381953313125000000) := rfl
  have hInt10 : (1381953313125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1381953313125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7934445679867132483 : Int) * 1381953313125000000 = (7934445679867132483 : Int) * 1381953313125000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P07U / q11EdgeS003G005082Y) = q11EdgeS003G005082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P07LogK : Int := 1
def q11EdgeS003G005082P07LogDown : Rat := ((896110099951 : Rat) / 1099511627776)
def q11EdgeS003G005082P07LogUp : Rat := ((56006881247 : Rat) / 68719476736)
def q11EdgeS003G005082P07LogY : Rat := ((-203401527825 : Rat) / 1995621727727)
theorem q11EdgeS003G005082P07LogK_exact : logRed q11EdgeS003G005082P07LogArgument = q11EdgeS003G005082P07LogK := by
  have hBridge1 : q11EdgeS003G005082P07LogArgument = N3.frac (64865223206419366504737325657073745289) (39794254722478839077226452642625390625) := rfl
  have hInt2 : (39794254722478839077226452642625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16270169648351049339756232161016612234 : Int) * 64865223206419366504737325657073745289 + (-26520616938465939633642071933235812793 : Int) * 39794254722478839077226452642625390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P07LogArgument.num = (64865223206419366504737325657073745289 : Int) ∧ q11EdgeS003G005082P07LogArgument.den = (39794254722478839077226452642625390625 : Nat) := N3.canonical hInt2 (16270169648351049339756232161016612234) (-26520616938465939633642071933235812793) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 64865223206419366504737325657073745289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64865223206419366504737325657073745289 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64865223206419366504737325657073745289 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39794254722478839077226452642625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39794254722478839077226452642625390625 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39794254722478839077226452642625390625 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79588509444957678154452905285250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64865223206419366504737325657073745289 : Int) * 1 * (79588509444957678154452905285250781250 : Int) = (64865223206419366504737325657073745289 : Int) * 39794254722478839077226452642625390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P07LogArgument / pow2z (1 : Int)) = N3.frac (64865223206419366504737325657073745289) (79588509444957678154452905285250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (79588509444957678154452905285250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79588509444957678154452905285250781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64865223206419366504737325657073745289 : Int) * 3 ≤ (4 : Int) * 79588509444957678154452905285250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123758368160572613103599644169781889133 rfl
  have hBridge42 : (q11EdgeS003G005082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (79588509444957678154452905285250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79588509444957678154452905285250781249 rfl
  have hInt45 : (2 : Int) * 79588509444957678154452905285250781250 ≤ (64865223206419366504737325657073745289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35418650729342743205306166400719673367 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64865223206419366504737325657073745289 : Int) - (Nat.log2 39794254722478839077226452642625390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G005082P07LogDown_exact : rdn (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK) = q11EdgeS003G005082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogArgument = N3.frac (64865223206419366504737325657073745289) (39794254722478839077226452642625390625) := rfl
  have hInt10 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79588509444957678154452905285250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64865223206419366504737325657073745289 : Int) * 1 * (79588509444957678154452905285250781250 : Int) = (64865223206419366504737325657073745289 : Int) * 39794254722478839077226452642625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK) = N3.frac (64865223206419366504737325657073745289) (79588509444957678154452905285250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79588509444957678154452905285250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896110099951 : Int) * 79588509444957678154452905285250781250 ≤ (64865223206419366504737325657073745289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71595214162786377625748699542864828514 rfl
  have hInt18 : (64865223206419366504737325657073745289 : Int) * 1099511627776 < ((896110099951 : Int)+1) * 79588509444957678154452905285250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7993295282171300528704205742385952735 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK)) = N3.frac (896110099951) 1099511627776 := root129_rdn_cert (896110099951 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P07LogDown = N3.frac (896110099951) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896110099951 : Int) * 1099511627776 = (896110099951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK)) = q11EdgeS003G005082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P07LogUp_exact : rup (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK) = q11EdgeS003G005082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogArgument = N3.frac (64865223206419366504737325657073745289) (39794254722478839077226452642625390625) := rfl
  have hInt10 : (39794254722478839077226452642625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79588509444957678154452905285250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64865223206419366504737325657073745289 : Int) * 1 * (79588509444957678154452905285250781250 : Int) = (64865223206419366504737325657073745289 : Int) * 39794254722478839077226452642625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK) = N3.frac (64865223206419366504737325657073745289) (79588509444957678154452905285250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79588509444957678154452905285250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896110099952 : Int)-1) * 79588509444957678154452905285250781250 < (64865223206419366504737325657073745289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71595214162786377625748699542864828513 rfl
  have hInt18 : (64865223206419366504737325657073745289 : Int) * 1099511627776 ≤ (896110099952 : Int) * 79588509444957678154452905285250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7993295282171300528704205742385952736 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK)) = N3.frac (896110099952) 1099511627776 := root129_rup_cert (896110099952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P07LogUp = N3.frac (56006881247) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896110099952 : Int) * 68719476736 = (56006881247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P07LogArgument / pow2z q11EdgeS003G005082P07LogK)) = q11EdgeS003G005082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P07LogY_exact : logCoordinate q11EdgeS003G005082P07LogDown = q11EdgeS003G005082P07LogY := by
  have hBridge1 : q11EdgeS003G005082P07LogDown = N3.frac (896110099951) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((896110099951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-203401527825 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P07LogDown - (1 : Rat)) = N3.frac (-203401527825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((896110099951 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1995621727727 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P07LogDown + (1 : Rat)) = N3.frac (1995621727727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-203401527825 : Int) * 1099511627776 * (1995621727727 : Int) = (-203401527825 : Int) * 1099511627776 * (1995621727727 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P07LogDown - (1 : Rat)) / (q11EdgeS003G005082P07LogDown + (1 : Rat))) = N3.frac (-203401527825) (1995621727727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P07LogDown = ((q11EdgeS003G005082P07LogDown - (1 : Rat)) / (q11EdgeS003G005082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P07LogDown = N3.frac (-203401527825) (1995621727727) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt23 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-203401527825 : Int) * 1995621727727 = (-203401527825 : Int) * 1995621727727 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P07LogDown = q11EdgeS003G005082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P07LogH0 : Rat := ((77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348 : Rat) / 77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973)
def q11EdgeS003G005082P07LogH1 : Rat := ((19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637 : Rat) / 58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911)
def q11EdgeS003G005082P07LogH2 : Rat := ((4900008680696756156839270478964367657389073354729021355502642386665556191328 : Rat) / 24318124192451133702702404843882001047533394114819100995988598729645397847265)
def q11EdgeS003G005082P07LogH3 : Rat := ((175885538873906404335862261870148879557800912213751 : Rat) / 1221247310255247454243403092735159781056467572623757)
def q11EdgeS003G005082P07LogH4 : Rat := ((44179916515630959969527444 : Rat) / 394268101937433555538066371)
def q11EdgeS003G005082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P07LogP1 : Rat := ((41372181521544249230625 : Rat) / 3982506080176096520586529)
def q11EdgeS003G005082P07LogP2 : Rat := ((1711657403851607429365460391786285904437890625 : Rat) / 15860354678639577327836403801755321831902176267841)
def q11EdgeS003G005082P07LogP3 : Rat := ((70815000814843875340479835431819683726986667580760744870754150390625 : Rat) / 63163958941431516110915337256836366357229595103426236353217139557520513889)
def q11EdgeS003G005082P07LogP4 : Rat := ((2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625 : Rat) / 251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281)
def q11EdgeS003G005082P07LogP5 : Rat := ((121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625 : Rat) / 1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649)
def q11EdgeS003G005082P07LogP6 : Rat := ((5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625 : Rat) / 3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321)
theorem q11EdgeS003G005082P07LogH6_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 6 0 = q11EdgeS003G005082P07LogH6 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P07LogH5_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 5 1 = q11EdgeS003G005082P07LogH5 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41372181521544249230625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3982506080176096520586529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH6)) = q11EdgeS003G005082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 5 0 q11EdgeS003G005082P07LogH6 q11EdgeS003G005082P07LogH5 q11EdgeS003G005082P07LogH6_exact hBridge32
theorem q11EdgeS003G005082P07LogH4_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 4 2 = q11EdgeS003G005082P07LogH4 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH4 = N3.frac (44179916515630959969527444) (394268101937433555538066371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43807566881937061726451819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41372181521544249230625 : Int) * (1 : Int) * (43807566881937061726451819 : Int) = (41372181521544249230625 : Int) * 3982506080176096520586529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH5) = N3.frac (41372181521544249230625) (43807566881937061726451819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43807566881937061726451819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394268101937433555538066371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43807566881937061726451819 + (41372181521544249230625 : Int) * 9) * (394268101937433555538066371 : Int) = (44179916515630959969527444 : Int) * 9 * 43807566881937061726451819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH5)) = N3.frac (44179916515630959969527444) (394268101937433555538066371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394268101937433555538066371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394268101937433555538066371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44179916515630959969527444 : Int) * 394268101937433555538066371 = (44179916515630959969527444 : Int) * 394268101937433555538066371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH5)) = q11EdgeS003G005082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 4 1 q11EdgeS003G005082P07LogH5 q11EdgeS003G005082P07LogH4 q11EdgeS003G005082P07LogH5_exact hBridge32
theorem q11EdgeS003G005082P07LogH3_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 3 3 = q11EdgeS003G005082P07LogH3 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH3 = N3.frac (175885538873906404335862261870148879557800912213751) (1221247310255247454243403092735159781056467572623757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P07LogH4 = N3.frac (44179916515630959969527444) (394268101937433555538066371) := rfl
  have hInt19 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394268101937433555538066371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174463901465035350606200441819308540150923938946251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41372181521544249230625 : Int) * (44179916515630959969527444 : Int) * (174463901465035350606200441819308540150923938946251 : Int) = (203091058410150532808831435834334200982424752500 : Int) * 3982506080176096520586529 * 394268101937433555538066371 := rfl
  have hBridge23 : ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH4) = N3.frac (203091058410150532808831435834334200982424752500) (174463901465035350606200441819308540150923938946251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174463901465035350606200441819308540150923938946251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1221247310255247454243403092735159781056467572623757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174463901465035350606200441819308540150923938946251 + (203091058410150532808831435834334200982424752500 : Int) * 7) * (1221247310255247454243403092735159781056467572623757 : Int) = (175885538873906404335862261870148879557800912213751 : Int) * 7 * 174463901465035350606200441819308540150923938946251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH4)) = N3.frac (175885538873906404335862261870148879557800912213751) (1221247310255247454243403092735159781056467572623757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1221247310255247454243403092735159781056467572623757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221247310255247454243403092735159781056467572623757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175885538873906404335862261870148879557800912213751 : Int) * 1221247310255247454243403092735159781056467572623757 = (175885538873906404335862261870148879557800912213751 : Int) * 1221247310255247454243403092735159781056467572623757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH4)) = q11EdgeS003G005082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 3 2 q11EdgeS003G005082P07LogH4 q11EdgeS003G005082P07LogH3 q11EdgeS003G005082P07LogH4_exact hBridge32
theorem q11EdgeS003G005082P07LogH2_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 2 4 = q11EdgeS003G005082P07LogH2 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH2 = N3.frac (4900008680696756156839270478964367657389073354729021355502642386665556191328) (24318124192451133702702404843882001047533394114819100995988598729645397847265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P07LogH3 = N3.frac (175885538873906404335862261870148879557800912213751) (1221247310255247454243403092735159781056467572623757) := rfl
  have hInt19 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1221247310255247454243403092735159781056467572623757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4863624838490226740540480968776400209506678822963820199197719745929079569453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41372181521544249230625 : Int) * (175885538873906404335862261870148879557800912213751 : Int) * (4863624838490226740540480968776400209506678822963820199197719745929079569453 : Int) = (7276768441305883259757902037593489576478906353040231260984528147295324375 : Int) * 3982506080176096520586529 * 1221247310255247454243403092735159781056467572623757 := rfl
  have hBridge23 : ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH3) = N3.frac (7276768441305883259757902037593489576478906353040231260984528147295324375) (4863624838490226740540480968776400209506678822963820199197719745929079569453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4863624838490226740540480968776400209506678822963820199197719745929079569453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24318124192451133702702404843882001047533394114819100995988598729645397847265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4863624838490226740540480968776400209506678822963820199197719745929079569453 + (7276768441305883259757902037593489576478906353040231260984528147295324375 : Int) * 5) * (24318124192451133702702404843882001047533394114819100995988598729645397847265 : Int) = (4900008680696756156839270478964367657389073354729021355502642386665556191328 : Int) * 5 * 4863624838490226740540480968776400209506678822963820199197719745929079569453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH3)) = N3.frac (4900008680696756156839270478964367657389073354729021355502642386665556191328) (24318124192451133702702404843882001047533394114819100995988598729645397847265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24318124192451133702702404843882001047533394114819100995988598729645397847265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24318124192451133702702404843882001047533394114819100995988598729645397847265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4900008680696756156839270478964367657389073354729021355502642386665556191328 : Int) * 24318124192451133702702404843882001047533394114819100995988598729645397847265 = (4900008680696756156839270478964367657389073354729021355502642386665556191328 : Int) * 24318124192451133702702404843882001047533394114819100995988598729645397847265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH3)) = q11EdgeS003G005082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 2 3 q11EdgeS003G005082P07LogH3 q11EdgeS003G005082P07LogH2 q11EdgeS003G005082P07LogH3_exact hBridge32
theorem q11EdgeS003G005082P07LogH1_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 1 5 = q11EdgeS003G005082P07LogH1 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH1 = N3.frac (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637) (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P07LogH2 = N3.frac (4900008680696756156839270478964367657389073354729021355502642386665556191328) (24318124192451133702702404843882001047533394114819100995988598729645397847265) := rfl
  have hInt19 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24318124192451133702702404843882001047533394114819100995988598729645397847265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19369415490982813426277395940191259812503842710217507859295097656637186370958989218083808714351698637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41372181521544249230625 : Int) * (4900008680696756156839270478964367657389073354729021355502642386665556191328 : Int) * (19369415490982813426277395940191259812503842710217507859295097656637186370958989218083808714351698637 : Int) = (40544809718985750086230734940844687120488982419631426411226750118873513679028932953241193859404000 : Int) * 3982506080176096520586529 * 24318124192451133702702404843882001047533394114819100995988598729645397847265 := rfl
  have hBridge23 : ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH2) = N3.frac (40544809718985750086230734940844687120488982419631426411226750118873513679028932953241193859404000) (19369415490982813426277395940191259812503842710217507859295097656637186370958989218083808714351698637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19369415490982813426277395940191259812503842710217507859295097656637186370958989218083808714351698637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19369415490982813426277395940191259812503842710217507859295097656637186370958989218083808714351698637 + (40544809718985750086230734940844687120488982419631426411226750118873513679028932953241193859404000 : Int) * 3) * (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 : Int) = (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637 : Int) * 3 * 19369415490982813426277395940191259812503842710217507859295097656637186370958989218083808714351698637 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH2)) = N3.frac (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637) (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637 : Int) * 58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 = (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637 : Int) * 58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH2)) = q11EdgeS003G005082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 1 4 q11EdgeS003G005082P07LogH2 q11EdgeS003G005082P07LogH1 q11EdgeS003G005082P07LogH2_exact hBridge32
theorem q11EdgeS003G005082P07LogH0_exact : hsum (q11EdgeS003G005082P07LogY ^ 2) 0 6 = q11EdgeS003G005082P07LogH0 := by
  have hBridge1 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt2 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge6 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge8 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P07LogH0 = N3.frac (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348) (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P07LogH1 = N3.frac (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637) (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911) := rfl
  have hInt19 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41372181521544249230625 : Int) * (19491049920139770676536088145013793873865309657476402138528777906993806911996076016943532295929910637 : Int) * (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) = (268795751780501045014691184041978517637134769933283859041721367197809875677076335543732053736459561427800810853370751219375 : Int) * 3982506080176096520586529 * 58108246472948440278832187820573779437511528130652523577885292969911559112876967654251426143055095911 := rfl
  have hBridge23 : ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH1) = N3.frac (268795751780501045014691184041978517637134769933283859041721367197809875677076335543732053736459561427800810853370751219375) (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 + (268795751780501045014691184041978517637134769933283859041721367197809875677076335543732053736459561427800810853370751219375 : Int) * 1) * (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) = (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348 : Int) * 1 * 77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH1)) = N3.frac (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348) (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348 : Int) * 77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 = (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348 : Int) * 77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P07LogY ^ 2) * q11EdgeS003G005082P07LogH1)) = q11EdgeS003G005082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 0 5 q11EdgeS003G005082P07LogH1 q11EdgeS003G005082P07LogH0 q11EdgeS003G005082P07LogH1_exact hBridge32
theorem q11EdgeS003G005082P07LogP0_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P07LogP0 := by
  have hBridge1 : q11EdgeS003G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P07LogP1_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P07LogP1 := by
  have hBridge1 : q11EdgeS003G005082P07LogP1 = N3.frac (41372181521544249230625) (3982506080176096520586529) := rfl
  have hBridge2 : q11EdgeS003G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt4 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge8 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge10 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41372181521544249230625 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1 * 3982506080176096520586529 := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogP0 * (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41372181521544249230625 : Int) * 3982506080176096520586529 = (41372181521544249230625 : Int) * 3982506080176096520586529 := rfl
  have hBridge19 : (q11EdgeS003G005082P07LogP0 * (q11EdgeS003G005082P07LogY ^ 2)) = q11EdgeS003G005082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 0 q11EdgeS003G005082P07LogP0 q11EdgeS003G005082P07LogP1 q11EdgeS003G005082P07LogP0_exact hBridge19
theorem q11EdgeS003G005082P07LogP2_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P07LogP2 := by
  have hBridge1 : q11EdgeS003G005082P07LogP2 = N3.frac (1711657403851607429365460391786285904437890625) (15860354678639577327836403801755321831902176267841) := rfl
  have hBridge2 : q11EdgeS003G005082P07LogP1 = N3.frac (41372181521544249230625) (3982506080176096520586529) := rfl
  have hBridge3 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt4 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge8 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge10 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge9.trans hBridge8
  have hInt11 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15860354678639577327836403801755321831902176267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41372181521544249230625 : Int) * (41372181521544249230625 : Int) * (15860354678639577327836403801755321831902176267841 : Int) = (1711657403851607429365460391786285904437890625 : Int) * 3982506080176096520586529 * 3982506080176096520586529 := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogP1 * (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (1711657403851607429365460391786285904437890625) (15860354678639577327836403801755321831902176267841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15860354678639577327836403801755321831902176267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15860354678639577327836403801755321831902176267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1711657403851607429365460391786285904437890625 : Int) * 15860354678639577327836403801755321831902176267841 = (1711657403851607429365460391786285904437890625 : Int) * 15860354678639577327836403801755321831902176267841 := rfl
  have hBridge19 : (q11EdgeS003G005082P07LogP1 * (q11EdgeS003G005082P07LogY ^ 2)) = q11EdgeS003G005082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 1 q11EdgeS003G005082P07LogP1 q11EdgeS003G005082P07LogP2 q11EdgeS003G005082P07LogP1_exact hBridge19
theorem q11EdgeS003G005082P07LogP3_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P07LogP3 := by
  have hBridge1 : q11EdgeS003G005082P07LogP3 = N3.frac (70815000814843875340479835431819683726986667580760744870754150390625) (63163958941431516110915337256836366357229595103426236353217139557520513889) := rfl
  have hBridge2 : q11EdgeS003G005082P07LogP2 = N3.frac (1711657403851607429365460391786285904437890625) (15860354678639577327836403801755321831902176267841) := rfl
  have hBridge3 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt4 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge8 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge10 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge9.trans hBridge8
  have hInt11 : (15860354678639577327836403801755321831902176267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63163958941431516110915337256836366357229595103426236353217139557520513889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1711657403851607429365460391786285904437890625 : Int) * (41372181521544249230625 : Int) * (63163958941431516110915337256836366357229595103426236353217139557520513889 : Int) = (70815000814843875340479835431819683726986667580760744870754150390625 : Int) * 15860354678639577327836403801755321831902176267841 * 3982506080176096520586529 := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogP2 * (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (70815000814843875340479835431819683726986667580760744870754150390625) (63163958941431516110915337256836366357229595103426236353217139557520513889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63163958941431516110915337256836366357229595103426236353217139557520513889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63163958941431516110915337256836366357229595103426236353217139557520513889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70815000814843875340479835431819683726986667580760744870754150390625 : Int) * 63163958941431516110915337256836366357229595103426236353217139557520513889 = (70815000814843875340479835431819683726986667580760744870754150390625 : Int) * 63163958941431516110915337256836366357229595103426236353217139557520513889 := rfl
  have hBridge19 : (q11EdgeS003G005082P07LogP2 * (q11EdgeS003G005082P07LogY ^ 2)) = q11EdgeS003G005082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 2 q11EdgeS003G005082P07LogP2 q11EdgeS003G005082P07LogP3 q11EdgeS003G005082P07LogP2_exact hBridge19
theorem q11EdgeS003G005082P07LogP4_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P07LogP4 := by
  have hBridge1 : q11EdgeS003G005082P07LogP4 = N3.frac (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625) (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281) := rfl
  have hBridge2 : q11EdgeS003G005082P07LogP3 = N3.frac (70815000814843875340479835431819683726986667580760744870754150390625) (63163958941431516110915337256836366357229595103426236353217139557520513889) := rfl
  have hBridge3 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt4 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge8 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge10 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge9.trans hBridge8
  have hInt11 : (63163958941431516110915337256836366357229595103426236353217139557520513889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70815000814843875340479835431819683726986667580760744870754150390625 : Int) * (41372181521544249230625 : Int) * (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 : Int) = (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625 : Int) * 63163958941431516110915337256836366357229595103426236353217139557520513889 * 3982506080176096520586529 := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogP3 * (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625) (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625 : Int) * 251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 = (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625 : Int) * 251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 := rfl
  have hBridge19 : (q11EdgeS003G005082P07LogP3 * (q11EdgeS003G005082P07LogY ^ 2)) = q11EdgeS003G005082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 3 q11EdgeS003G005082P07LogP3 q11EdgeS003G005082P07LogP4 q11EdgeS003G005082P07LogP3_exact hBridge19
theorem q11EdgeS003G005082P07LogP5_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P07LogP5 := by
  have hBridge1 : q11EdgeS003G005082P07LogP5 = N3.frac (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625) (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649) := rfl
  have hBridge2 : q11EdgeS003G005082P07LogP4 = N3.frac (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625) (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281) := rfl
  have hBridge3 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt4 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge8 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge10 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge9.trans hBridge8
  have hInt11 : (251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2929771068160024731571614957959000934845796695010262790444472059573180418054248199462890625 : Int) * (41372181521544249230625 : Int) * (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 : Int) = (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625 : Int) * 251550850532244330211394752470016361201348606626201400770066203332950472350116743091997515770801281 * 3982506080176096520586529 := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogP4 * (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625) (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625 : Int) * 1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 = (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625 : Int) * 1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 := rfl
  have hBridge19 : (q11EdgeS003G005082P07LogP4 * (q11EdgeS003G005082P07LogY ^ 2)) = q11EdgeS003G005082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 4 q11EdgeS003G005082P07LogP4 q11EdgeS003G005082P07LogP5 q11EdgeS003G005082P07LogP4_exact hBridge19
theorem q11EdgeS003G005082P07LogP6_exact : (q11EdgeS003G005082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P07LogP6 := by
  have hBridge1 : q11EdgeS003G005082P07LogP6 = N3.frac (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625) (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321) := rfl
  have hBridge2 : q11EdgeS003G005082P07LogP5 = N3.frac (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625) (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649) := rfl
  have hBridge3 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hInt4 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge8 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge10 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge9.trans hBridge8
  have hInt11 : (1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121211020448485132320183631546337393940206922988909947728455185619852815559230034741776466082939610385894775390625 : Int) * (41372181521544249230625 : Int) * (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 : Int) = (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625 : Int) * 1001802791718131510641717530143719391194637368410482101124094141166584780442022957761561993551388413639177914123174424543649 * 3982506080176096520586529 := rfl
  have hBridge15 : (q11EdgeS003G005082P07LogP5 * (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625) (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625 : Int) * 3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 = (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625 : Int) * 3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 := rfl
  have hBridge19 : (q11EdgeS003G005082P07LogP5 * (q11EdgeS003G005082P07LogY ^ 2)) = q11EdgeS003G005082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07LogY ^ 2) 5 q11EdgeS003G005082P07LogP5 q11EdgeS003G005082P07LogP6 q11EdgeS003G005082P07LogP5_exact hBridge19
def q11EdgeS003G005082P07LogPositive : QI := ⟨((268604687301 : Rat) / 549755813888), ((537209374605 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P07LogPositive_exact : logPos q11EdgeS003G005082P07LogArgument q11EdgeS003G005082P07LogK = q11EdgeS003G005082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P07LogArgument q11EdgeS003G005082P07LogK q11EdgeS003G005082P07LogDown q11EdgeS003G005082P07LogUp q11EdgeS003G005082P07LogY q11EdgeS003G005082P07LogH0 q11EdgeS003G005082P07LogP6 q11EdgeS003G005082P07LogPositive
    q11EdgeS003G005082P07LogDown_exact q11EdgeS003G005082P07LogUp_exact q11EdgeS003G005082P07LogY_exact q11EdgeS003G005082P07LogH0_exact q11EdgeS003G005082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P07LogDown = N3.frac (896110099951) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P07LogUp = N3.frac (56006881247) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G005082P07LogY = N3.frac (-203401527825) (1995621727727) := rfl
  have hBridge7 : q11EdgeS003G005082P07LogH0 = N3.frac (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348) (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973) := rfl
  have hBridge8 : q11EdgeS003G005082P07LogP6 = N3.frac (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625) (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (896110099951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896110099950 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1995621727727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995621727726 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-203401527825 : Int) * 1 < (0 : Int) * 1995621727727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203401527824 rfl
  have hBridge16 : q11EdgeS003G005082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082P07LogY) = N3.frac (203401527825) (1995621727727) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-203401527825) (1995621727727))
  have hInt18 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-203401527825 : Int) * (77407610714076627364426941005108371639624212137540405645596970237024837969712844083184005557193367411644500198337801441080348 : Int) * (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) = (-15744826284526025240047642856030183921197465057637627545984679230401904425512663563045638120936421350485057036100424338567229501782683100 : Int) * 1995621727727 * 77138814962296126319412249821066393121987077367607121786555248869827028094035767747640273503456907850216699387484430689860973 := rfl
  have hBridge22 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0) = N3.frac (-15744826284526025240047642856030183921197465057637627545984679230401904425512663563045638120936421350485057036100424338567229501782683100) (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15744826284526025240047642856030183921197465057637627545984679230401904425512663563045638120936421350485057036100424338567229501782683100 : Int) * (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) = (-31489652569052050480095285712060367842394930115275255091969358460803808851025327126091276241872842700970114072200848677134459003565366200 : Int) * 1 * 153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) = N3.frac (-31489652569052050480095285712060367842394930115275255091969358460803808851025327126091276241872842700970114072200848677134459003565366200) (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7961903487991315740471499096110817099839500124213676556430907028595688477833307028401312553522941030741334914172464874856293062148362940042142963630367446808367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203401527825 : Int) * (5014764340406338728442700272100063847432138843886675382434282420836920287812794582925763292314881264377626795857321672499179840087890625 : Int) * (7961903487991315740471499096110817099839500124213676556430907028595688477833307028401312553522941030741334914172464874856293062148362940042142963630367446808367 : Int) = (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * 1995621727727 * 3989685709154846373305658934989939129933021808973504777494923042274974903647859649430103938925122489981174104523142075846906618193810549054641904321 := rfl
  have hBridge32 : ((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) = N3.frac (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625) (7961903487991315740471499096110817099839500124213676556430907028595688477833307028401312553522941030741334914172464874856293062148362940042142963630367446808367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1995621727727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-203401527825 : Int) * (-203401527825 : Int) * (3982506080176096520586529 : Int) = (41372181521544249230625 : Int) * 1995621727727 * 1995621727727 := rfl
  have hBridge37 : (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) = N3.frac (41372181521544249230625) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082P07LogY ^ 2) = (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogY) := pow_two q11EdgeS003G005082P07LogY
  have hBridge39 : (q11EdgeS003G005082P07LogY ^ 2) = N3.frac (41372181521544249230625) (3982506080176096520586529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3982506080176096520586529 - (41372181521544249230625 : Int) * 1) * (3982506080176096520586529 : Int) = (3941133898654552271355904 : Int) * 1 * 3982506080176096520586529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2)) = N3.frac (3941133898654552271355904) (3982506080176096520586529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7961903487991315740471499096110817099839500124213676556430907028595688477833307028401312553522941030741334914172464874856293062148362940042142963630367446808367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3982506080176096520586529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7879191419326343931858052972776138831555971051835342192995533003305989737344283734867670202532301815075519651658716695195971626287144672375273729730777020628992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3941133898654552271355904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * 3982506080176096520586529 * (7879191419326343931858052972776138831555971051835342192995533003305989737344283734867670202532301815075519651658716695195971626287144672375273729730777020628992 : Int) = (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * 7961903487991315740471499096110817099839500124213676556430907028595688477833307028401312553522941030741334914172464874856293062148362940042142963630367446808367 * (3941133898654552271355904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))) = N3.frac (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625) (7879191419326343931858052972776138831555971051835342192995533003305989737344283734867670202532301815075519651658716695195971626287144672375273729730777020628992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7879191419326343931858052972776138831555971051835342192995533003305989737344283734867670202532301815075519651658716695195971626287144672375273729730777020628992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * (3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 : Int) = (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * 1 * 7879191419326343931858052972776138831555971051835342192995533003305989737344283734867670202532301815075519651658716695195971626287144672375273729730777020628992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2)))) = N3.frac (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625) (3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G005082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G005082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56006881247 : Int) * 1099511627776 - (896110099951 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G005082P07LogUp - q11EdgeS003G005082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896110099951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (896110099951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (896110099951 : Int) = (1 : Int) * 1099511627776 * (896110099951 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082P07LogUp - q11EdgeS003G005082P07LogDown) / q11EdgeS003G005082P07LogDown) = N3.frac (1) (896110099951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31489652569052050480095285712060367842394930115275255091969358460803808851025327126091276241872842700970114072200848677134459003565366200 : Int) * 3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 - (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * 153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371) * (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) = (-5641133508950114869953828755418262248369222191957318767115023162787027609096790789671039135890403233626650684220689614882414580777793738182843105691553108622775 : Int) * 153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 * 3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) = N3.frac (-5641133508950114869953828755418262248369222191957318767115023162787027609096790789671039135890403233626650684220689614882414580777793738182843105691553108622775) (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5641133508950114869953828755418262248369222191957318767115023162787027609096790789671039135890403233626650684220689614882414580777793738182843105691553108622775 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472) * (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 : Int) = (6424858141872156565997176376371760885449016616784470248903248133956432445072028420474141897450274574445264278433137258072841415292647836477776384900092059778729537431111388637 : Int) * 27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogK : Rat) * L2.lo)) = N3.frac (6424858141872156565997176376371760885449016616784470248903248133956432445072028420474141897450274574445264278433137258072841415292647836477776384900092059778729537431111388637) (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31489652569052050480095285712060367842394930115275255091969358460803808851025327126091276241872842700970114072200848677134459003565366200 : Int) * 3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 + (1020010728520977678679713018313696207847744743854078933946949212055769201708861145749983912211148930157877038025038608898817465533316135406494140625 : Int) * 153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371) * (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) = (-5641133508935834719754535067916746266112830445047450340701066057711770320128010020847115079849903458855694599198479336350064040253210293665376679795862190654025 : Int) * 153939895189870753968544911447084662043676040807711343483435088669344677924661426656680785936255493751142478962999062213613337439689298371 * 3939595709663171965929026486388069415777985525917671096497766501652994868672141867433835101266150907537759825829358347597985813143572336187636864865388510314496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) = N3.frac (-5641133508935834719754535067916746266112830445047450340701066057711770320128010020847115079849903458855694599198479336350064040253210293665376679795862190654025) (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896110099951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5641133508935834719754535067916746266112830445047450340701066057711770320128010020847115079849903458855694599198479336350064040253210293665376679795862190654025 : Int) * 896110099951 + (1 : Int) * 27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472) * (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) = (-5641133508905060409801829317865289679296949384601391234076466475696022762958034373455088363719546090046604547178744561203826415640619112851744544399573907898953 : Int) * 27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 * 896110099951 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogUp - q11EdgeS003G005082P07LogDown) / q11EdgeS003G005082P07LogDown)) = N3.frac (-5641133508905060409801829317865289679296949384601391234076466475696022762958034373455088363719546090046604547178744561203826415640619112851744544399573907898953) (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5641133508905060409801829317865289679296949384601391234076466475696022762958034373455088363719546090046604547178744561203826415640619112851744544399573907898953 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472) * (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 : Int) = (6424858141893640206753581542769148758542514843312945065678094490239824656897514022723059351336097889422949721715649975334800721970456661858237344326964411938771088093179621923 : Int) * 27577169967642203761503185404716485910445898681423697675484365511570964080704993072036845708863056352764318780805508433185900692005006353313458054057719572201472 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogUp - q11EdgeS003G005082P07LogDown) / q11EdgeS003G005082P07LogDown)) + ((q11EdgeS003G005082P07LogK : Rat) * L2.hi)) = N3.frac (6424858141893640206753581542769148758542514843312945065678094490239824656897514022723059351336097889422949721715649975334800721970456661858237344326964411938771088093179621923) (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537209374602 : Int) * 13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 ≤ (6424858141872156565997176376371760885449016616784470248903248133956432445072028420474141897450274574445264278433137258072841415292647836477776384900092059778729537431111388637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7377079780528965877945616898727410766812026656680327840079600855900524292192754639653099422067547199113580998926661252097417940070897110962293417987647410132804385039619981312 rfl
  have hInt115 : (6424858141872156565997176376371760885449016616784470248903248133956432445072028420474141897450274574445264278433137258072841415292647836477776384900092059778729537431111388637 : Int) * 1099511627776 < ((537209374602 : Int)+1) * 13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5772739578126107174223794476660012705805074383885018723013758858402952079908548972119841074788692287945210533973914592279098732065889518387156719178242125867195614960380018687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogK : Rat) * L2.lo))) = N3.frac (537209374602) 1099511627776 := root129_rdn_cert (537209374602 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537209374605 : Int)-1) * 13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 < (6424858141893640206753581542769148758542514843312945065678094490239824656897514022723059351336097889422949721715649975334800721970456661858237344326964411938771088093179621923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4698953881848680177374872167427311514070355982284302403347897806574242518349063471966227929402351085451680325243240651734352966806495856922505103713063370378618064109985333247 rfl
  have hInt119 : (6424858141893640206753581542769148758542514843312945065678094490239824656897514022723059351336097889422949721715649975334800721970456661858237344326964411938771088093179621923 : Int) * 1099511627776 ≤ (537209374605 : Int) * 13149819358655073052169411375387423472617101040565346563093359714303476372101303611772940496856239487058791532900575844376516672136786629349450137165889536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8450865476806392874794539207960111958546745058281044159745461907729233853752240139806712567453888401607111207657335192642163705330290772426945033452826165621381935890014666752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogUp - q11EdgeS003G005082P07LogDown) / q11EdgeS003G005082P07LogDown)) + ((q11EdgeS003G005082P07LogK : Rat) * L2.hi))) = N3.frac (537209374605) 1099511627776 := root129_rup_cert (537209374605 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082P07LogPositive.lo = N3.frac (268604687301) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G005082P07LogPositive.hi = N3.frac (537209374605) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537209374602 : Int) * 549755813888 = (268604687301 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogK : Rat) * L2.lo))) = q11EdgeS003G005082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537209374605 : Int) * 1099511627776 = (537209374605 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082P07LogY * q11EdgeS003G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P07LogY) * q11EdgeS003G005082P07LogP6) / ((1 : Rat) - (q11EdgeS003G005082P07LogY ^ 2))))) + ((q11EdgeS003G005082P07LogUp - q11EdgeS003G005082P07LogDown) / q11EdgeS003G005082P07LogDown)) + ((q11EdgeS003G005082P07LogK : Rat) * L2.hi))) = q11EdgeS003G005082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082P07LogValue : QI := ⟨((268604687301 : Rat) / 549755813888), ((537209374605 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P07LogValue_exact : logI q11EdgeS003G005082P07LogArgument = q11EdgeS003G005082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P07LogArgument q11EdgeS003G005082P07LogK q11EdgeS003G005082P07LogPositive q11EdgeS003G005082P07LogValue q11EdgeS003G005082P07LogK_exact q11EdgeS003G005082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P07LogArgument = N3.frac (64865223206419366504737325657073745289) (39794254722478839077226452642625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39794254722478839077226452642625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39794254722478839077226452642625390624 rfl
  have hInt7 : (0 : Int) * 39794254722478839077226452642625390625 < (64865223206419366504737325657073745289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64865223206419366504737325657073745288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P07LogPositive.lo = N3.frac (268604687301) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G005082P07LogPositive.hi = N3.frac (537209374605) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082P07LogValue.lo = N3.frac (268604687301) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G005082P07LogValue.hi = N3.frac (537209374605) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268604687301 : Int) * 549755813888 = (268604687301 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G005082P07LogPositive.lo = q11EdgeS003G005082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (537209374605 : Int) * 1099511627776 = (537209374605 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082P07LogPositive.hi = q11EdgeS003G005082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P07AtanMagnitude : Rat := ((7934445679867132483 : Rat) / 1381953313125000000)
def q11EdgeS003G005082P07AtanReduced : Rat := ((1381953313125000000 : Rat) / 7934445679867132483)
def q11EdgeS003G005082P07AtanRatio : Rat := ((-2406632427367132483 : Rat) / 33119736032593529932)
def q11EdgeS003G005082P07AtanDown : Rat := ((-39947787251 : Rat) / 549755813888)
def q11EdgeS003G005082P07AtanUp : Rat := ((-79895574501 : Rat) / 1099511627776)
def q11EdgeS003G005082P07AtanIndex : Nat := 1
theorem q11EdgeS003G005082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P07AtanArgument = q11EdgeS003G005082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P07AtanArgument = N3.frac (7934445679867132483) (1381953313125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1381953313125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381953313124999999 rfl
  have hInt5 : (0 : Int) * 1381953313125000000 ≤ (7934445679867132483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7934445679867132483 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P07AtanMagnitude = N3.frac (7934445679867132483) (1381953313125000000) := rfl
  have hInt8 : (1381953313125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1381953313125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7934445679867132483 : Int) * 1381953313125000000 = (7934445679867132483 : Int) * 1381953313125000000 := rfl
  have hBridge11 : q11EdgeS003G005082P07AtanArgument = q11EdgeS003G005082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P07AtanMagnitude = q11EdgeS003G005082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P07AtanMagnitude = N3.frac (7934445679867132483) (1381953313125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1381953313125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381953313124999999 rfl
  have hInt5 : (1 : Int) * 1381953313125000000 < (7934445679867132483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6552492366742132482 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1381953313125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1381953313125000000 * (7934445679867132483 : Int) = (1381953313125000000 : Int) * 1 * (7934445679867132483 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P07AtanMagnitude) = N3.frac (1381953313125000000) (7934445679867132483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P07AtanReduced = N3.frac (1381953313125000000) (7934445679867132483) := rfl
  have hInt14 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1381953313125000000 : Int) * 7934445679867132483 = (1381953313125000000 : Int) * 7934445679867132483 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P07AtanMagnitude) = q11EdgeS003G005082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P07AtanIndex_exact : atIdx q11EdgeS003G005082P07AtanReduced = q11EdgeS003G005082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P07AtanReduced = N3.frac (1381953313125000000) (7934445679867132483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7934445679867132483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7934445679867132482 rfl
  have hInt12 : (1 : Int) * 7934445679867132483 ≤ (1381953313125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3121180825132867517 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7934445679867132483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7934445679867132482 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1381953313125000000 : Int) * 8 < (3 : Int) * 7934445679867132483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12747710534601397448 rfl
  have hBridge25 : q11EdgeS003G005082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G005082P07AtanIndex]
theorem q11EdgeS003G005082P07AtanRatio_exact : (q11EdgeS003G005082P07AtanReduced - (q11EdgeS003G005082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P07AtanReduced * ((q11EdgeS003G005082P07AtanIndex : Rat) / 4)) = q11EdgeS003G005082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P07AtanReduced = N3.frac (1381953313125000000) (7934445679867132483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G005082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G005082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31737782719468529932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1381953313125000000 : Int) * 4 - (1 : Int) * 7934445679867132483) * (31737782719468529932 : Int) = (-2406632427367132483 : Int) * 7934445679867132483 * 4 := rfl
  have hBridge16 : (q11EdgeS003G005082P07AtanReduced - ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2406632427367132483) (31737782719468529932) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1381953313125000000 : Int) * (1 : Int) * (7934445679867132483 : Int) = (345488328281250000 : Int) * 7934445679867132483 * 4 := rfl
  have hBridge22 : (q11EdgeS003G005082P07AtanReduced * ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (345488328281250000) (7934445679867132483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7934445679867132483 + (345488328281250000 : Int) * 1) * (7934445679867132483 : Int) = (8279934008148382483 : Int) * 1 * 7934445679867132483 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P07AtanReduced * ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8279934008148382483) (7934445679867132483) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31737782719468529932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7934445679867132483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33119736032593529932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8279934008148382483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2406632427367132483 : Int) * 7934445679867132483 * (33119736032593529932 : Int) = (-2406632427367132483 : Int) * 31737782719468529932 * (8279934008148382483 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P07AtanReduced - ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P07AtanReduced * ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2406632427367132483) (33119736032593529932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P07AtanRatio = N3.frac (-2406632427367132483) (33119736032593529932) := rfl
  have hInt35 : (33119736032593529932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33119736032593529932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2406632427367132483 : Int) * 33119736032593529932 = (-2406632427367132483 : Int) * 33119736032593529932 := rfl
  have hBridge38 : ((q11EdgeS003G005082P07AtanReduced - ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P07AtanReduced * ((q11EdgeS003G005082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P07AtanDown_exact : rdn q11EdgeS003G005082P07AtanRatio = q11EdgeS003G005082P07AtanDown := by
  have hBridge1 : q11EdgeS003G005082P07AtanRatio = N3.frac (-2406632427367132483) (33119736032593529932) := rfl
  have hInt2 : 0 < (33119736032593529932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79895574502 : Int) * 33119736032593529932 ≤ (-2406632427367132483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5708344620498346056 rfl
  have hInt4 : (-2406632427367132483 : Int) * 1099511627776 < ((-79895574502 : Int)+1) * 33119736032593529932 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27411391412095183875 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P07AtanRatio) = N3.frac (-79895574502) 1099511627776 := root129_rdn_cert (-79895574502 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79895574502 : Int) * 549755813888 = (-39947787251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P07AtanRatio) = q11EdgeS003G005082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P07AtanUp_exact : rup q11EdgeS003G005082P07AtanRatio = q11EdgeS003G005082P07AtanUp := by
  have hBridge1 : q11EdgeS003G005082P07AtanRatio = N3.frac (-2406632427367132483) (33119736032593529932) := rfl
  have hInt2 : 0 < (33119736032593529932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79895574501 : Int)-1) * 33119736032593529932 < (-2406632427367132483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5708344620498346055 rfl
  have hInt4 : (-2406632427367132483 : Int) * 1099511627776 ≤ (-79895574501 : Int) * 33119736032593529932 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27411391412095183876 rfl
  have hBridge5 : (rup q11EdgeS003G005082P07AtanRatio) = N3.frac (-79895574501) 1099511627776 := root129_rup_cert (-79895574501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P07AtanUp = N3.frac (-79895574501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79895574501 : Int) * 1099511627776 = (-79895574501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P07AtanRatio) = q11EdgeS003G005082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P07AtanH0 : Rat := ((8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G005082P07AtanH1 : Rat := ((9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G005082P07AtanH2 : Rat := ((19059780330697966605105376826245409374310062551832751653707190403726324317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G005082P07AtanH3 : Rat := ((9006064048722183238577645747284713659017675121839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G005082P07AtanH4 : Rat := ((3310183572583969807208975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G005082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P07AtanP1 : Rat := ((1595825706251158137001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G005082P07AtanP2 : Rat := ((2546659684732007658657611505193813085274001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G005082P07AtanP3 : Rat := ((4064024989968807844667534940052549067812322379198540038781411001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G005082P07AtanP4 : Rat := ((6485475549839328641900980772356679061011913677196991975028337781986437183281246548001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G005082P07AtanP5 : Rat := ((10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G005082P07AtanP6 : Rat := ((16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G005082P07AtanH6_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 6 0 = q11EdgeS003G005082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P07AtanH5_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 5 1 = q11EdgeS003G005082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1595825706251158137001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH6)) = q11EdgeS003G005082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P07AtanDown ^ 2) 5 0 q11EdgeS003G005082P07AtanH6 q11EdgeS003G005082P07AtanH5 q11EdgeS003G005082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_febc8da5ce1a0286 : q11EdgeS003G005082P07AtanH4 = N3.frac (3310183572583969807208975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanH4_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 4 2 = q11EdgeS003G005082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH4 = N3.frac (3310183572583969807208975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_febc8da5ce1a0286
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1595825706251158137001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1595825706251158137001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH5) = N3.frac (-1595825706251158137001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1595825706251158137001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310183572583969807208975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH5)) = N3.frac (3310183572583969807208975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310183572583969807208975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310183572583969807208975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH5)) = q11EdgeS003G005082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P07AtanDown ^ 2) 4 1 q11EdgeS003G005082P07AtanH5 q11EdgeS003G005082P07AtanH4 q11EdgeS003G005082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3be07bf7ab9aba06 : q11EdgeS003G005082P07AtanH3 = N3.frac (9006064048722183238577645747284713659017675121839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanH3_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 3 3 = q11EdgeS003G005082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH3 = N3.frac (9006064048722183238577645747284713659017675121839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3be07bf7ab9aba06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P07AtanH4 = N3.frac (3310183572583969807208975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_febc8da5ce1a0286
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1595825706251158137001 : Int) * (3310183572583969807208975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5282476037539795401093450735326789300486783975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH4) = N3.frac (-5282476037539795401093450735326789300486783975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5282476037539795401093450735326789300486783975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006064048722183238577645747284713659017675121839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH4)) = N3.frac (9006064048722183238577645747284713659017675121839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006064048722183238577645747284713659017675121839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006064048722183238577645747284713659017675121839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH4)) = q11EdgeS003G005082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P07AtanDown ^ 2) 3 2 q11EdgeS003G005082P07AtanH4 q11EdgeS003G005082P07AtanH3 q11EdgeS003G005082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_116b1968e8d039cb : q11EdgeS003G005082P07AtanH2 = N3.frac (19059780330697966605105376826245409374310062551832751653707190403726324317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanH2_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 2 4 = q11EdgeS003G005082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH2 = N3.frac (19059780330697966605105376826245409374310062551832751653707190403726324317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_116b1968e8d039cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P07AtanH3 = N3.frac (9006064048722183238577645747284713659017675121839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3be07bf7ab9aba06
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1595825706251158137001 : Int) * (9006064048722183238577645747284713659017675121839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14372108521095242732753284797301035976882303804711975440665348929064839 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH3) = N3.frac (-14372108521095242732753284797301035976882303804711975440665348929064839) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14372108521095242732753284797301035976882303804711975440665348929064839 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19059780330697966605105376826245409374310062551832751653707190403726324317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH3)) = N3.frac (19059780330697966605105376826245409374310062551832751653707190403726324317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19059780330697966605105376826245409374310062551832751653707190403726324317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19059780330697966605105376826245409374310062551832751653707190403726324317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH3)) = q11EdgeS003G005082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P07AtanDown ^ 2) 2 3 q11EdgeS003G005082P07AtanH3 q11EdgeS003G005082P07AtanH2 q11EdgeS003G005082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66816fb3ea7f134f : q11EdgeS003G005082P07AtanH1 = N3.frac (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanH1_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 1 5 = q11EdgeS003G005082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH1 = N3.frac (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66816fb3ea7f134f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P07AtanH2 = N3.frac (19059780330697966605105376826245409374310062551832751653707190403726324317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_116b1968e8d039cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1595825706251158137001 : Int) * (19059780330697966605105376826245409374310062551832751653707190403726324317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-30416087407228014949863116160696298842985248934762958881946034546783586370919381465719243753317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH2) = N3.frac (-30416087407228014949863116160696298842985248934762958881946034546783586370919381465719243753317) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-30416087407228014949863116160696298842985248934762958881946034546783586370919381465719243753317 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH2)) = N3.frac (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH2)) = q11EdgeS003G005082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P07AtanDown ^ 2) 1 4 q11EdgeS003G005082P07AtanH2 q11EdgeS003G005082P07AtanH1 q11EdgeS003G005082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54b5bb131e187b9f : q11EdgeS003G005082P07AtanH0 = N3.frac (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanH0_exact : hsum (-q11EdgeS003G005082P07AtanDown ^ 2) 0 6 = q11EdgeS003G005082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge8 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (-1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P07AtanH0 = N3.frac (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54b5bb131e187b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P07AtanH1 = N3.frac (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66816fb3ea7f134f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1595825706251158137001 : Int) * (9606556672314065520855801222221462655712185545291541530527558094494871817053454975083191734417563 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15330390086237369140362893441433620277040854793863835631191925826814015190531962145070792311082601284279675094894548563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH1) = N3.frac (-15330390086237369140362893441433620277040854793863835631191925826814015190531962145070792311082601284279675094894548563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15330390086237369140362893441433620277040854793863835631191925826814015190531962145070792311082601284279675094894548563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH1)) = N3.frac (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P07AtanDown ^ 2)) * q11EdgeS003G005082P07AtanH1)) = q11EdgeS003G005082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P07AtanDown ^ 2) 0 5 q11EdgeS003G005082P07AtanH1 q11EdgeS003G005082P07AtanH0 q11EdgeS003G005082P07AtanH1_exact hBridge33
theorem q11EdgeS003G005082P07AtanP0_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_46737834d960ae0d : q11EdgeS003G005082P07AtanP1 = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanP1_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP1 = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46737834d960ae0d
  have hBridge2 : q11EdgeS003G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge10 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1595825706251158137001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07AtanP0 * (q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1595825706251158137001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1595825706251158137001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P07AtanP0 * (q11EdgeS003G005082P07AtanDown ^ 2)) = q11EdgeS003G005082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07AtanDown ^ 2) 0 q11EdgeS003G005082P07AtanP0 q11EdgeS003G005082P07AtanP1 q11EdgeS003G005082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_966facf81ef553b2 : q11EdgeS003G005082P07AtanP2 = N3.frac (2546659684732007658657611505193813085274001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanP2_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP2 = N3.frac (2546659684732007658657611505193813085274001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_966facf81ef553b2
  have hBridge2 : q11EdgeS003G005082P07AtanP1 = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46737834d960ae0d
  have hBridge3 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge10 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1595825706251158137001 : Int) * (1595825706251158137001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2546659684732007658657611505193813085274001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07AtanP1 * (q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (2546659684732007658657611505193813085274001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2546659684732007658657611505193813085274001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2546659684732007658657611505193813085274001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P07AtanP1 * (q11EdgeS003G005082P07AtanDown ^ 2)) = q11EdgeS003G005082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07AtanDown ^ 2) 1 q11EdgeS003G005082P07AtanP1 q11EdgeS003G005082P07AtanP2 q11EdgeS003G005082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96260bd8f838ea06 : q11EdgeS003G005082P07AtanP3 = N3.frac (4064024989968807844667534940052549067812322379198540038781411001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanP3_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP3 = N3.frac (4064024989968807844667534940052549067812322379198540038781411001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_96260bd8f838ea06
  have hBridge2 : q11EdgeS003G005082P07AtanP2 = N3.frac (2546659684732007658657611505193813085274001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_966facf81ef553b2
  have hBridge3 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge10 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2546659684732007658657611505193813085274001 : Int) * (1595825706251158137001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4064024989968807844667534940052549067812322379198540038781411001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07AtanP2 * (q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (4064024989968807844667534940052549067812322379198540038781411001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4064024989968807844667534940052549067812322379198540038781411001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4064024989968807844667534940052549067812322379198540038781411001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P07AtanP2 * (q11EdgeS003G005082P07AtanDown ^ 2)) = q11EdgeS003G005082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07AtanDown ^ 2) 2 q11EdgeS003G005082P07AtanP2 q11EdgeS003G005082P07AtanP3 q11EdgeS003G005082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9915c988438250be : q11EdgeS003G005082P07AtanP4 = N3.frac (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanP4_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP4 = N3.frac (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9915c988438250be
  have hBridge2 : q11EdgeS003G005082P07AtanP3 = N3.frac (4064024989968807844667534940052549067812322379198540038781411001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_96260bd8f838ea06
  have hBridge3 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge10 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4064024989968807844667534940052549067812322379198540038781411001 : Int) * (1595825706251158137001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07AtanP3 * (q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P07AtanP3 * (q11EdgeS003G005082P07AtanDown ^ 2)) = q11EdgeS003G005082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07AtanDown ^ 2) 3 q11EdgeS003G005082P07AtanP3 q11EdgeS003G005082P07AtanP4 q11EdgeS003G005082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c4de9d67baeca33 : q11EdgeS003G005082P07AtanP5 = N3.frac (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanP5_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP5 = N3.frac (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5c4de9d67baeca33
  have hBridge2 : q11EdgeS003G005082P07AtanP4 = N3.frac (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9915c988438250be
  have hBridge3 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge10 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6485475549839328641900980772356679061011913677196991975028337781986437183281246548001 : Int) * (1595825706251158137001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07AtanP4 * (q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P07AtanP4 * (q11EdgeS003G005082P07AtanDown ^ 2)) = q11EdgeS003G005082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07AtanDown ^ 2) 4 q11EdgeS003G005082P07AtanP4 q11EdgeS003G005082P07AtanP5 q11EdgeS003G005082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2be13901d34bd99c : q11EdgeS003G005082P07AtanP6 = N3.frac (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanP6_exact : (q11EdgeS003G005082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P07AtanP6 = N3.frac (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2be13901d34bd99c
  have hBridge2 : q11EdgeS003G005082P07AtanP5 = N3.frac (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5c4de9d67baeca33
  have hBridge3 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39947787251 : Int) * (-39947787251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595825706251158137001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P07AtanDown ^ 2) = (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanDown) := pow_two q11EdgeS003G005082P07AtanDown
  have hBridge10 : (q11EdgeS003G005082P07AtanDown ^ 2) = N3.frac (1595825706251158137001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10349688599696964773190835729718952444254579811566964072656559311074245031939900729026190580922893480685001 : Int) * (1595825706251158137001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P07AtanP5 * (q11EdgeS003G005082P07AtanDown ^ 2)) = N3.frac (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P07AtanP5 * (q11EdgeS003G005082P07AtanDown ^ 2)) = q11EdgeS003G005082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P07AtanDown ^ 2) 5 q11EdgeS003G005082P07AtanP5 q11EdgeS003G005082P07AtanP6 q11EdgeS003G005082P07AtanP5_exact hBridge19
def q11EdgeS003G005082P07AtanSeries : QI := ⟨((-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699 : Rat) / (45045 * 2 ^ 507)), ((-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G005082P07AtanShifted : QI := ⟨((310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G005082P07AtanPositive : QI := ⟨((2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G005082P07AtanValue : QI := ⟨((768753667891 : Rat) / 549755813888), ((192188416973 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ef28fbbea2d106a9 : q11EdgeS003G005082P07AtanSeries.lo = N3.frac (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_981ff0201359dbb1 : q11EdgeS003G005082P07AtanSeries.hi = N3.frac (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanSeries_exact : atser q11EdgeS003G005082P07AtanRatio = q11EdgeS003G005082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P07AtanRatio q11EdgeS003G005082P07AtanDown q11EdgeS003G005082P07AtanUp q11EdgeS003G005082P07AtanH0 q11EdgeS003G005082P07AtanP6 q11EdgeS003G005082P07AtanSeries
    q11EdgeS003G005082P07AtanDown_exact q11EdgeS003G005082P07AtanUp_exact q11EdgeS003G005082P07AtanH0_exact q11EdgeS003G005082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P07AtanDown = N3.frac (-39947787251) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082P07AtanUp = N3.frac (-79895574501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P07AtanH0 = N3.frac (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54b5bb131e187b9f
  have hBridge7 : q11EdgeS003G005082P07AtanP6 = N3.frac (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2be13901d34bd99c
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-39947787251 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39947787250 rfl
  have hBridge11 : q11EdgeS003G005082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-39947787251 : Int) * (8722458504026202340974637039166414177137442125824553617453021619498717244856689463042156892372196291220998148035544967597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-348442916624514458046732960427564467932836766228764440862055748142838229764939904653781510780647802149307673041588953951408644705847 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanH0) = N3.frac (-348442916624514458046732960427564467932836766228764440862055748142838229764939904653781510780647802149307673041588953951408644705847) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G005082P07AtanDown) = N3.frac (39947787251) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39947787251) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (39947787251 : Int) * (16516299119090968702474773426697707278055428936747492979159013385171851737984552040682740484390926371617506942274919228483822001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) = N3.frac (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) / (13 : Rat)) = N3.frac (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-348442916624514458046732960427564467932836766228764440862055748142838229764939904653781510780647802149307673041588953951408644705847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanH0) - (((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) / (13 : Rat))) = N3.frac (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-348442916624514458046732960427564467932836766228764440862055748142838229764939904653781510780647802149307673041588953951408644705847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (659789603383324730241961766044148253833232576150737985439060443609906451302721480445732013658093413008181532077014011292680780591301109251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1369035325349907590412058773691471924531522987162832718323251963128344043533466154085882602137919905804457340604564366879447285292323412070311039550222631269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanH0) + (((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) / (13 : Rat))) = N3.frac (-1369035325349907590412058773691471924531522987162832718323251963128344043533466154085882602137919905804457340604564366879447285292323412070311039550222631269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79895574501 : Int) * 549755813888 - (-39947787251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G005082P07AtanUp - q11EdgeS003G005082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1369035325349907590412058773691471924531522987162832718323251963128344043533466154085882602137919905804457340604564366879447285292323412070311039550222631269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanH0) + (((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P07AtanUp - q11EdgeS003G005082P07AtanDown)) = N3.frac (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G005082P07AtanSeries.lo = N3.frac (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef28fbbea2d106a9
  have hBridge53 : q11EdgeS003G005082P07AtanSeries.hi = N3.frac (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_981ff0201359dbb1
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanH0) - (((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) / (13 : Rat))) = q11EdgeS003G005082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G005082P07AtanDown * q11EdgeS003G005082P07AtanH0) + (((-q11EdgeS003G005082P07AtanDown) * q11EdgeS003G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P07AtanUp - q11EdgeS003G005082P07AtanDown)) = q11EdgeS003G005082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8826f5b5d14739a3 : q11EdgeS003G005082P07AtanShifted.lo = N3.frac (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42ef1e20c2cffca2 : q11EdgeS003G005082P07AtanShifted.hi = N3.frac (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanShifted_exact : atanS q11EdgeS003G005082P07AtanReduced = q11EdgeS003G005082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P07AtanReduced q11EdgeS003G005082P07AtanRatio q11EdgeS003G005082P07AtanIndex q11EdgeS003G005082P07AtanSeries q11EdgeS003G005082P07AtanShifted
    q11EdgeS003G005082P07AtanIndex_exact q11EdgeS003G005082P07AtanRatio_exact q11EdgeS003G005082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G005082P07AtanSeries.lo = N3.frac (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef28fbbea2d106a9
  have hBridge9 : q11EdgeS003G005082P07AtanSeries.hi = N3.frac (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_981ff0201359dbb1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1369035325349912162754010220131852501326561673110231782625004687742583136222340370737590129997779394727311991191916513577464578999421670348120537266909740699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G005082P07AtanSeries.lo) = N3.frac (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1369035325332742165186352734865472895330347062328549807759733454157341757736795637731495841596132895500197697557580186689949755833299308790956359275366449509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G005082P07AtanSeries.hi) = N3.frac (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G005082P07AtanShifted.lo = N3.frac (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8826f5b5d14739a3
  have hBridge21 : q11EdgeS003G005082P07AtanShifted.hi = N3.frac (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42ef1e20c2cffca2
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G005082P07AtanSeries.lo) = q11EdgeS003G005082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G005082P07AtanSeries.hi) = q11EdgeS003G005082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G005082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e9a8a296fedd26d3 : q11EdgeS003G005082P07AtanPositive.lo = N3.frac (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e8f0f1ce24eaf9b : q11EdgeS003G005082P07AtanPositive.hi = N3.frac (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P07AtanPositive_exact : atanP q11EdgeS003G005082P07AtanMagnitude = q11EdgeS003G005082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P07AtanMagnitude q11EdgeS003G005082P07AtanReduced q11EdgeS003G005082P07AtanShifted q11EdgeS003G005082P07AtanPositive
    q11EdgeS003G005082P07AtanReduced_exact q11EdgeS003G005082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P07AtanMagnitude = N3.frac (7934445679867132483) (1381953313125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1381953313125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381953313124999999 rfl
  have hInt7 : (1 : Int) * 1381953313125000000 < (7934445679867132483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6552492366742132482 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P07AtanShifted.lo = N3.frac (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8826f5b5d14739a3
  have hBridge24 : q11EdgeS003G005082P07AtanShifted.hi = N3.frac (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42ef1e20c2cffca2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (310381908996129780109298980881904022110896656978230811507062295210740972082807857668269896386430263922176898103092996729586126078418168122587946218684586571791315670224299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P07AtanShifted.hi) = N3.frac (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (310381908994492321536395857548054484843868887123261465361333183952040801473641989187289765504399497249065762585076721591324005261055096388425769421795538995106142732595797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P07AtanShifted.lo) = N3.frac (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P07AtanPositive.lo = N3.frac (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9a8a296fedd26d3
  have hBridge46 : q11EdgeS003G005082P07AtanPositive.hi = N3.frac (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e8f0f1ce24eaf9b
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P07AtanShifted.hi) = q11EdgeS003G005082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P07AtanShifted.lo) = q11EdgeS003G005082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P07AtanValue_exact : atanI q11EdgeS003G005082P07AtanArgument = q11EdgeS003G005082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P07AtanArgument q11EdgeS003G005082P07AtanMagnitude q11EdgeS003G005082P07AtanPositive q11EdgeS003G005082P07AtanValue
    q11EdgeS003G005082P07AtanMagnitude_exact q11EdgeS003G005082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P07AtanArgument = N3.frac (7934445679867132483) (1381953313125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1381953313125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381953313124999999 rfl
  have hInt7 : (0 : Int) * 1381953313125000000 ≤ (7934445679867132483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7934445679867132483 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P07AtanPositive.lo = N3.frac (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9a8a296fedd26d3
  have hBridge10 : q11EdgeS003G005082P07AtanPositive.hi = N3.frac (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e8f0f1ce24eaf9b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1537507335782 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1441843591627250102651868942634644405106556867945652922975071588942845805731907646327967556815885242780155761672544073883240410270090569695814137165558951962030907857043456 rfl
  have hInt13 : (2516934128413598849037791916074321375463496997066193817141348633338162489121379355784929071838653641288599081632973054834162557449381159930037025946673682976973933320516181 : Int) * 1099511627776 < ((1537507335782 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 358081700519743434149206861730580250796746854759545483302697694210112529949837535858518054864050703983292610965712071119325401755170752692945427351817048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P07AtanPositive.lo) = N3.frac (1537507335782) 1099511627776 := root129_rdn_cert (1537507335782 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1537507335784 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1442323050283929607824851806567008443663585807614316166139101283520320437761768032433374178173168368017558094491625843633657372673968523208340565612802342237953751030693887 rfl
  have hInt17 : (2516934128415236307619694665868905880414530145942989286566594263210388651761934070681673994399093133872642645209389009706241920129935512389212031803689037165602904080731563 : Int) * 1099511627776 ≤ (1537507335784 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 357602241863063928976223997798216212239717915090882240138667999632637897919977149753111433506767578745890278146630301368908439351292799180418998904573657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G005082P07AtanPositive.hi) = N3.frac (1537507335784) 1099511627776 := root129_rup_cert (1537507335784 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P07AtanValue.lo = N3.frac (768753667891) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G005082P07AtanValue.hi = N3.frac (192188416973) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537507335782 : Int) * 549755813888 = (768753667891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P07AtanPositive.lo) = q11EdgeS003G005082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537507335784 : Int) * 137438953472 = (192188416973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P07AtanPositive.hi) = q11EdgeS003G005082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P07 : EV := ⟨⟨((-708280322071 : Rat) / 1099511627776), ((-177070080517 : Rat) / 274877906944)⟩, ⟨((268604687301 : Rat) / 1099511627776), ((537209374605 : Rat) / 2199023255552)⟩, ⟨((768753667891 : Rat) / 549755813888), ((192188416973 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G005082P07AtU_exact : edge q11EdgeS003G005082P07U q11EdgeS003G005082Y = q11EdgeS003G005082P07 := by
  refine q11Edge082_exact q11EdgeS003G005082P07U q11EdgeS003G005082Y q11EdgeS003G005082P07LogArgument q11EdgeS003G005082P07AtanArgument q11EdgeS003G005082P07LogValue q11EdgeS003G005082P07AtanValue q11EdgeS003G005082P07
    q11EdgeS003G005082P07LogArgument_exact q11EdgeS003G005082P07AtanArgument_exact q11EdgeS003G005082P07LogValue_exact q11EdgeS003G005082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P07U = N3.frac (7934445679867132483) (6308268757946100625) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (6308268757946100625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6308268757946100624 rfl
  have hInt18 : (0 : Int) * 6308268757946100625 ≤ (7934445679867132483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7934445679867132483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P07LogValue.lo = N3.frac (268604687301) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G005082P07LogValue.hi = N3.frac (537209374605) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (268604687301 : Int) * (1099511627776 : Int) = (268604687301 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) = N3.frac (268604687301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (537209374605 : Int) * (2199023255552 : Int) = (537209374605 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) = N3.frac (537209374605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P07AtanValue.lo = N3.frac (768753667891) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G005082P07AtanValue.hi = N3.frac (192188416973) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((268604687301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830906940475 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) - (1 : Rat)) = N3.frac (-830906940475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (277440594019912113306625638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7934445679867132483 : Int) * (-830906940475 : Int) * (277440594019912113306625638400 : Int) = (-263711439368939214238440797977 : Int) * 6308268757946100625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) - (1 : Rat))) = N3.frac (-263711439368939214238440797977) (277440594019912113306625638400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (768753667891 : Int) * (86700185631222535408320512 : Int) = (26559541957974084534234375 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.lo) = N3.frac (26559541957974084534234375) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (277440594019912113306625638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277440594019912113306625638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-263711439368939214238440797977 : Int) * 86700185631222535408320512 + (26559541957974084534234375 : Int) * 277440594019912113306625638400) * (277440594019912113306625638400 : Int) = (-178720905103422143728890797977 : Int) * 277440594019912113306625638400 * 86700185631222535408320512 := rfl
  have hBridge57 : ((q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.lo)) = N3.frac (-178720905103422143728890797977) (277440594019912113306625638400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((537209374605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661813880947 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1661813880947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6308268757946100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7934445679867132483 : Int) * (-1661813880947 : Int) * (13872029700995605665331281920000 : Int) = (-13185571968423157374882438501401 : Int) * 6308268757946100625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) - (1 : Rat))) = N3.frac (-13185571968423157374882438501401) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21675046407805633852080128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (192188416973 : Int) * (21675046407805633852080128 : Int) = (6639885489502158341765625 : Int) * 10093230012713761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.hi) = N3.frac (6639885489502158341765625) (21675046407805633852080128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21675046407805633852080128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13185571968423157374882438501401 : Int) * 21675046407805633852080128 + (6639885489502158341765625 : Int) * 13872029700995605665331281920000) * (13872029700995605665331281920000 : Int) = (-8936045255141776036152438501401 : Int) * 13872029700995605665331281920000 * 21675046407805633852080128 := rfl
  have hBridge77 : ((q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.hi)) = N3.frac (-8936045255141776036152438501401) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277440594019912113306625638400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-708280322071 : Int) * 277440594019912113306625638400 ≤ (-178720905103422143728890797977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129201320494900221539147317248 rfl
  have hInt80 : (-178720905103422143728890797977 : Int) * 1099511627776 < ((-708280322071 : Int)+1) * 277440594019912113306625638400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148239273525011891767478321151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.lo))) = N3.frac (-708280322071) 1099511627776 := root129_rdn_cert (-708280322071 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13872029700995605665331281920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-708280322068 : Int)-1) * 13872029700995605665331281920000 < (-8936045255141776036152438501401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10965947424964705131089125965823 rfl
  have hInt84 : (-8936045255141776036152438501401 : Int) * 1099511627776 ≤ (-708280322068 : Int) * 13872029700995605665331281920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2906082276030900534242155954176 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.hi))) = N3.frac (-708280322068) 1099511627776 := root129_rup_cert (-708280322068 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P07.g.lo = N3.frac (-708280322071) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-708280322071 : Int) * 1099511627776 = (-708280322071 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.lo))) = q11EdgeS003G005082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P07.g.hi = N3.frac (-177070080517) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-708280322068 : Int) * 274877906944 = (-177070080517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P07AtanValue.hi))) = q11EdgeS003G005082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P07.l.lo = N3.frac (268604687301) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (268604687301 : Int) * 1099511627776 = (268604687301 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.lo) = q11EdgeS003G005082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P07.l.hi = N3.frac (537209374605) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (537209374605 : Int) * 2199023255552 = (537209374605 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P07LogValue.hi) = q11EdgeS003G005082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P07.a.lo = N3.frac (768753667891) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (768753667891 : Int) * 549755813888 = (768753667891 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G005082P07AtanValue.lo = q11EdgeS003G005082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P07.a.hi = N3.frac (192188416973) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192188416973 : Int) * 137438953472 = (192188416973 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G005082P07AtanValue.hi = q11EdgeS003G005082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P07_exact : edge (q11EdgeS003G005082X - pinnedEdge 7) q11EdgeS003G005082Y = q11EdgeS003G005082P07 := by
  rw [q11EdgeS003G005082P07U_exact]
  exact q11EdgeS003G005082P07AtU_exact

end Li2Lean.P0.Q11Data
end
