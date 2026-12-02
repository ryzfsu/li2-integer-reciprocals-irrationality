/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G016.Coordinates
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
def q11EdgeS001G016082P02U : Rat := ((148841988055034211581 : Rat) / 78271896254945845000)
def q11EdgeS001G016082P02LogArgument : Rat := ((22214120115250064560337653000342274519561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082P02AtanArgument : Rat := ((148841988055034211581 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082P02U_exact : q11EdgeS001G016082X - pinnedEdge 2 = q11EdgeS001G016082P02U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (16 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (148841988055034211581 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 2) = N3.frac (148841988055034211581) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P02U = N3.frac (148841988055034211581) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148841988055034211581 : Int) * 78271896254945845000 = (148841988055034211581 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 2) = q11EdgeS001G016082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P02LogArgument_exact : q11EdgeS001G016082P02U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P02LogArgument := by
  have hBridge1 : q11EdgeS001G016082P02U = N3.frac (148841988055034211581) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148841988055034211581 : Int) * (148841988055034211581 : Int) * (6126489743345005395941623882764025000000 : Int) = (22153937408174946922486090500342274519561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082P02U * q11EdgeS001G016082P02U) = N3.frac (22153937408174946922486090500342274519561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02U ^ 2) = (q11EdgeS001G016082P02U * q11EdgeS001G016082P02U) := pow_two q11EdgeS001G016082P02U
  have hBridge8 : (q11EdgeS001G016082P02U ^ 2) = N3.frac (22153937408174946922486090500342274519561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22153937408174946922486090500342274519561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (22214120115250064560337653000342274519561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P02U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (22214120115250064560337653000342274519561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P02LogArgument = N3.frac (22214120115250064560337653000342274519561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22214120115250064560337653000342274519561 : Int) * 6126489743345005395941623882764025000000 = (22214120115250064560337653000342274519561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P02U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P02AtanArgument_exact : q11EdgeS001G016082P02U / q11EdgeS001G016082Y = q11EdgeS001G016082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P02U = N3.frac (148841988055034211581) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148841988055034211581 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (148841988055034211581 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P02U / q11EdgeS001G016082Y) = N3.frac (148841988055034211581) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P02AtanArgument = N3.frac (148841988055034211581) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148841988055034211581 : Int) * 7757751418750000000 = (148841988055034211581 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P02U / q11EdgeS001G016082Y) = q11EdgeS001G016082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P02LogK : Int := 2
def q11EdgeS001G016082P02LogDown : Rat := ((498341717499 : Rat) / 549755813888)
def q11EdgeS001G016082P02LogUp : Rat := ((996683434999 : Rat) / 1099511627776)
def q11EdgeS001G016082P02LogY : Rat := ((-51414096389 : Rat) / 1048097531387)
theorem q11EdgeS001G016082P02LogK_exact : logRed q11EdgeS001G016082P02LogArgument = q11EdgeS001G016082P02LogK := by
  have hBridge1 : q11EdgeS001G016082P02LogArgument = N3.frac (22214120115250064560337653000342274519561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (290711381785997834325721041173646618041 : Int) * 22214120115250064560337653000342274519561 + (-1054094240650523770877303997683456986230 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P02LogArgument.num = (22214120115250064560337653000342274519561 : Int) ∧ q11EdgeS001G016082P02LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (290711381785997834325721041173646618041) (-1054094240650523770877303997683456986230) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22214120115250064560337653000342274519561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22214120115250064560337653000342274519561 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22214120115250064560337653000342274519561 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22214120115250064560337653000342274519561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (22214120115250064560337653000342274519561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P02LogArgument / pow2z (2 : Int)) = N3.frac (22214120115250064560337653000342274519561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24505958973380021583766495531056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24505958973380021583766495531056099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22214120115250064560337653000342274519561 : Int) * 3 ≤ (4 : Int) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31381475547769892654053023123197576441317 rfl
  have hBridge42 : (q11EdgeS001G016082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24505958973380021583766495531056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24505958973380021583766495531056099999999 rfl
  have hInt45 : (2 : Int) * 24505958973380021583766495531056100000000 ≤ (22214120115250064560337653000342274519561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17630442398990150513479967938914623558683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22214120115250064560337653000342274519561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G016082P02LogDown_exact : rdn (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK) = q11EdgeS001G016082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogArgument = N3.frac (22214120115250064560337653000342274519561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22214120115250064560337653000342274519561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (22214120115250064560337653000342274519561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK) = N3.frac (22214120115250064560337653000342274519561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24505958973380021583766495531056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996683434998 : Int) * 24505958973380021583766495531056100000000 ≤ (22214120115250064560337653000342274519561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21721651490171657952174607507375662926336 rfl
  have hInt18 : (22214120115250064560337653000342274519561 : Int) * 1099511627776 < ((996683434998 : Int)+1) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2784307483208363631591888023680437073663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK)) = N3.frac (996683434998) 1099511627776 := root129_rdn_cert (996683434998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P02LogDown = N3.frac (498341717499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996683434998 : Int) * 549755813888 = (498341717499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK)) = q11EdgeS001G016082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P02LogUp_exact : rup (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK) = q11EdgeS001G016082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogArgument = N3.frac (22214120115250064560337653000342274519561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22214120115250064560337653000342274519561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (22214120115250064560337653000342274519561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK) = N3.frac (22214120115250064560337653000342274519561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24505958973380021583766495531056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996683434999 : Int)-1) * 24505958973380021583766495531056100000000 < (22214120115250064560337653000342274519561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21721651490171657952174607507375662926335 rfl
  have hInt18 : (22214120115250064560337653000342274519561 : Int) * 1099511627776 ≤ (996683434999 : Int) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2784307483208363631591888023680437073664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK)) = N3.frac (996683434999) 1099511627776 := root129_rup_cert (996683434999 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P02LogUp = N3.frac (996683434999) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996683434999 : Int) * 1099511627776 = (996683434999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P02LogArgument / pow2z q11EdgeS001G016082P02LogK)) = q11EdgeS001G016082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P02LogY_exact : logCoordinate q11EdgeS001G016082P02LogDown = q11EdgeS001G016082P02LogY := by
  have hBridge1 : q11EdgeS001G016082P02LogDown = N3.frac (498341717499) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498341717499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51414096389 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P02LogDown - (1 : Rat)) = N3.frac (-51414096389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498341717499 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048097531387 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P02LogDown + (1 : Rat)) = N3.frac (1048097531387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51414096389 : Int) * 549755813888 * (1048097531387 : Int) = (-51414096389 : Int) * 549755813888 * (1048097531387 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P02LogDown - (1 : Rat)) / (q11EdgeS001G016082P02LogDown + (1 : Rat))) = N3.frac (-51414096389) (1048097531387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P02LogDown = ((q11EdgeS001G016082P02LogDown - (1 : Rat)) / (q11EdgeS001G016082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P02LogDown = N3.frac (-51414096389) (1048097531387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt23 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51414096389 : Int) * 1048097531387 = (-51414096389 : Int) * 1048097531387 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P02LogDown = q11EdgeS001G016082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P02LogH0 : Rat := ((5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132 : Rat) / 5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785)
def q11EdgeS001G016082P02LogH1 : Rat := ((1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107 : Rat) / 5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265)
def q11EdgeS001G016082P02LogH2 : Rat := ((920217860520075837889005616184394839533657918479159753382108709478698492512 : Rat) / 4593179601355766087798270574800227162775927786050379691036067116778732735185)
def q11EdgeS001G016082P02LogH3 : Rat := ((119689390851112947531198491862595455627568996941695 : Rat) / 836257502219975657525211849889356413534231281075173)
def q11EdgeS001G016082P02LogH4 : Rat := ((12107383472062234397135348 : Rat) / 108752335094652821564233131)
def q11EdgeS001G016082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P02LogP1 : Rat := ((2643409307497382839321 : Rat) / 1098508435299523450143769)
def q11EdgeS001G016082P02LogP2 : Rat := ((6987612766963793102453823609945019703741041 : Rat) / 1206720782424207298016178715569056873786769525361)
def q11EdgeS001G016082P02LogP3 : Rat := ((18471120625379631497156962389967481082574810410218596218296273161 : Rat) / 1325592958544232637171218059105404664581797340851480430313439283341625609)
def q11EdgeS001G016082P02LogP4 : Rat := ((48826732181035396729907064709065615013750325147841739207147166296532742901010787763681 : Rat) / 1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321)
def q11EdgeS001G016082P02LogP5 : Rat := ((129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601 : Rat) / 1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849)
def q11EdgeS001G016082P02LogP6 : Rat := ((341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921 : Rat) / 1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881)
theorem q11EdgeS001G016082P02LogH6_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 6 0 = q11EdgeS001G016082P02LogH6 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P02LogH5_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 5 1 = q11EdgeS001G016082P02LogH5 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2643409307497382839321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098508435299523450143769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH6)) = q11EdgeS001G016082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 5 0 q11EdgeS001G016082P02LogH6 q11EdgeS001G016082P02LogH5 q11EdgeS001G016082P02LogH6_exact hBridge32
theorem q11EdgeS001G016082P02LogH4_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 4 2 = q11EdgeS001G016082P02LogH4 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH4 = N3.frac (12107383472062234397135348) (108752335094652821564233131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12083592788294757951581459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2643409307497382839321 : Int) * (1 : Int) * (12083592788294757951581459 : Int) = (2643409307497382839321 : Int) * 1098508435299523450143769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH5) = N3.frac (2643409307497382839321) (12083592788294757951581459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12083592788294757951581459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108752335094652821564233131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12083592788294757951581459 + (2643409307497382839321 : Int) * 9) * (108752335094652821564233131 : Int) = (12107383472062234397135348 : Int) * 9 * 12083592788294757951581459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH5)) = N3.frac (12107383472062234397135348) (108752335094652821564233131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108752335094652821564233131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108752335094652821564233131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12107383472062234397135348 : Int) * 108752335094652821564233131 = (12107383472062234397135348 : Int) * 108752335094652821564233131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH5)) = q11EdgeS001G016082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 4 1 q11EdgeS001G016082P02LogH5 q11EdgeS001G016082P02LogH4 q11EdgeS001G016082P02LogH5_exact hBridge32
theorem q11EdgeS001G016082P02LogH3_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 3 3 = q11EdgeS001G016082P02LogH3 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH3 = N3.frac (119689390851112947531198491862595455627568996941695) (836257502219975657525211849889356413534231281075173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P02LogH4 = N3.frac (12107383472062234397135348) (108752335094652821564233131) := rfl
  have hInt19 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108752335094652821564233131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119465357459996522503601692841336630504890183010739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2643409307497382839321 : Int) * (12107383472062234397135348 : Int) * (119465357459996522503601692841336630504890183010739 : Int) = (32004770159489289656685574465546446096973418708 : Int) * 1098508435299523450143769 * 108752335094652821564233131 := rfl
  have hBridge23 : ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH4) = N3.frac (32004770159489289656685574465546446096973418708) (119465357459996522503601692841336630504890183010739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119465357459996522503601692841336630504890183010739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (836257502219975657525211849889356413534231281075173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119465357459996522503601692841336630504890183010739 + (32004770159489289656685574465546446096973418708 : Int) * 7) * (836257502219975657525211849889356413534231281075173 : Int) = (119689390851112947531198491862595455627568996941695 : Int) * 7 * 119465357459996522503601692841336630504890183010739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH4)) = N3.frac (119689390851112947531198491862595455627568996941695) (836257502219975657525211849889356413534231281075173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (836257502219975657525211849889356413534231281075173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (836257502219975657525211849889356413534231281075173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119689390851112947531198491862595455627568996941695 : Int) * 836257502219975657525211849889356413534231281075173 = (119689390851112947531198491862595455627568996941695 : Int) * 836257502219975657525211849889356413534231281075173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH4)) = q11EdgeS001G016082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 3 2 q11EdgeS001G016082P02LogH4 q11EdgeS001G016082P02LogH3 q11EdgeS001G016082P02LogH4_exact hBridge32
theorem q11EdgeS001G016082P02LogH2_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 2 4 = q11EdgeS001G016082P02LogH2 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH2 = N3.frac (920217860520075837889005616184394839533657918479159753382108709478698492512) (4593179601355766087798270574800227162775927786050379691036067116778732735185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P02LogH3 = N3.frac (119689390851112947531198491862595455627568996941695) (836257502219975657525211849889356413534231281075173) := rfl
  have hInt19 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (836257502219975657525211849889356413534231281075173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (918635920271153217559654114960045432555185557210075938207213423355746547037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2643409307497382839321 : Int) * (119689390851112947531198491862595455627568996941695 : Int) * (918635920271153217559654114960045432555185557210075938207213423355746547037 : Int) = (316388049784524065870300244869881395694472253816763034979057224590389095 : Int) * 1098508435299523450143769 * 836257502219975657525211849889356413534231281075173 := rfl
  have hBridge23 : ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH3) = N3.frac (316388049784524065870300244869881395694472253816763034979057224590389095) (918635920271153217559654114960045432555185557210075938207213423355746547037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (918635920271153217559654114960045432555185557210075938207213423355746547037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4593179601355766087798270574800227162775927786050379691036067116778732735185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 918635920271153217559654114960045432555185557210075938207213423355746547037 + (316388049784524065870300244869881395694472253816763034979057224590389095 : Int) * 5) * (4593179601355766087798270574800227162775927786050379691036067116778732735185 : Int) = (920217860520075837889005616184394839533657918479159753382108709478698492512 : Int) * 5 * 918635920271153217559654114960045432555185557210075938207213423355746547037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH3)) = N3.frac (920217860520075837889005616184394839533657918479159753382108709478698492512) (4593179601355766087798270574800227162775927786050379691036067116778732735185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4593179601355766087798270574800227162775927786050379691036067116778732735185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4593179601355766087798270574800227162775927786050379691036067116778732735185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (920217860520075837889005616184394839533657918479159753382108709478698492512 : Int) * 4593179601355766087798270574800227162775927786050379691036067116778732735185 = (920217860520075837889005616184394839533657918479159753382108709478698492512 : Int) * 4593179601355766087798270574800227162775927786050379691036067116778732735185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH3)) = q11EdgeS001G016082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 2 3 q11EdgeS001G016082P02LogH3 q11EdgeS001G016082P02LogH2 q11EdgeS001G016082P02LogH3_exact hBridge32
theorem q11EdgeS001G016082P02LogH1_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 1 5 = q11EdgeS001G016082P02LogH1 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH1 = N3.frac (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107) (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P02LogH2 = N3.frac (920217860520075837889005616184394839533657918479159753382108709478698492512) (4593179601355766087798270574800227162775927786050379691036067116778732735185) := rfl
  have hInt19 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4593179601355766087798270574800227162775927786050379691036067116778732735185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2643409307497382839321 : Int) * (920217860520075837889005616184394839533657918479159753382108709478698492512 : Int) * (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) = (2432512457424096902480991948768580871213152337041449132668390122225294075915888771157301017664352 : Int) * 1098508435299523450143769 * 4593179601355766087798270574800227162775927786050379691036067116778732735185 := rfl
  have hBridge23 : ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH2) = N3.frac (2432512457424096902480991948768580871213152337041449132668390122225294075915888771157301017664352) (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 + (2432512457424096902480991948768580871213152337041449132668390122225294075915888771157301017664352 : Int) * 3) * (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) = (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107 : Int) * 3 * 5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH2)) = N3.frac (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107) (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107 : Int) * 5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 = (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107 : Int) * 5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH2)) = q11EdgeS001G016082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 1 4 q11EdgeS001G016082P02LogH2 q11EdgeS001G016082P02LogH1 q11EdgeS001G016082P02LogH2_exact hBridge32
theorem q11EdgeS001G016082P02LogH0_exact : hsum (q11EdgeS001G016082P02LogY ^ 2) 0 6 = q11EdgeS001G016082P02LogH0 := by
  have hBridge1 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt2 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge6 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge8 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P02LogH0 = N3.frac (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132) (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P02LogH1 = N3.frac (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107) (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265) := rfl
  have hInt19 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2643409307497382839321 : Int) * (1684314691435761258456284784931437254037810269261717699782540916038659251829591566857060372635935107 : Int) * (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) = (4452333132095873726769768589938333641896241093393282230026685213532298703171163732315693945257840872789016545555563942347 : Int) * 1098508435299523450143769 * 5045646536935011484661411378948006019499791350774028751949617577749301873261027034257709214854812265 := rfl
  have hBridge23 : ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH1) = N3.frac (4452333132095873726769768589938333641896241093393282230026685213532298703171163732315693945257840872789016545555563942347) (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 + (4452333132095873726769768589938333641896241093393282230026685213532298703171163732315693945257840872789016545555563942347 : Int) * 1) * (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) = (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132 : Int) * 1 * 5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH1)) = N3.frac (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132) (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132 : Int) * 5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 = (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132 : Int) * 5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P02LogY ^ 2) * q11EdgeS001G016082P02LogH1)) = q11EdgeS001G016082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 0 5 q11EdgeS001G016082P02LogH1 q11EdgeS001G016082P02LogH0 q11EdgeS001G016082P02LogH1_exact hBridge32
theorem q11EdgeS001G016082P02LogP0_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P02LogP0 := by
  have hBridge1 : q11EdgeS001G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P02LogP1_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P02LogP1 := by
  have hBridge1 : q11EdgeS001G016082P02LogP1 = N3.frac (2643409307497382839321) (1098508435299523450143769) := rfl
  have hBridge2 : q11EdgeS001G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt4 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge8 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge10 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2643409307497382839321 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1 * 1098508435299523450143769 := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogP0 * (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2643409307497382839321 : Int) * 1098508435299523450143769 = (2643409307497382839321 : Int) * 1098508435299523450143769 := rfl
  have hBridge19 : (q11EdgeS001G016082P02LogP0 * (q11EdgeS001G016082P02LogY ^ 2)) = q11EdgeS001G016082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 0 q11EdgeS001G016082P02LogP0 q11EdgeS001G016082P02LogP1 q11EdgeS001G016082P02LogP0_exact hBridge19
theorem q11EdgeS001G016082P02LogP2_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P02LogP2 := by
  have hBridge1 : q11EdgeS001G016082P02LogP2 = N3.frac (6987612766963793102453823609945019703741041) (1206720782424207298016178715569056873786769525361) := rfl
  have hBridge2 : q11EdgeS001G016082P02LogP1 = N3.frac (2643409307497382839321) (1098508435299523450143769) := rfl
  have hBridge3 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt4 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge8 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge10 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge9.trans hBridge8
  have hInt11 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206720782424207298016178715569056873786769525361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2643409307497382839321 : Int) * (2643409307497382839321 : Int) * (1206720782424207298016178715569056873786769525361 : Int) = (6987612766963793102453823609945019703741041 : Int) * 1098508435299523450143769 * 1098508435299523450143769 := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogP1 * (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (6987612766963793102453823609945019703741041) (1206720782424207298016178715569056873786769525361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1206720782424207298016178715569056873786769525361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1206720782424207298016178715569056873786769525361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6987612766963793102453823609945019703741041 : Int) * 1206720782424207298016178715569056873786769525361 = (6987612766963793102453823609945019703741041 : Int) * 1206720782424207298016178715569056873786769525361 := rfl
  have hBridge19 : (q11EdgeS001G016082P02LogP1 * (q11EdgeS001G016082P02LogY ^ 2)) = q11EdgeS001G016082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 1 q11EdgeS001G016082P02LogP1 q11EdgeS001G016082P02LogP2 q11EdgeS001G016082P02LogP1_exact hBridge19
theorem q11EdgeS001G016082P02LogP3_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P02LogP3 := by
  have hBridge1 : q11EdgeS001G016082P02LogP3 = N3.frac (18471120625379631497156962389967481082574810410218596218296273161) (1325592958544232637171218059105404664581797340851480430313439283341625609) := rfl
  have hBridge2 : q11EdgeS001G016082P02LogP2 = N3.frac (6987612766963793102453823609945019703741041) (1206720782424207298016178715569056873786769525361) := rfl
  have hBridge3 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt4 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge8 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge10 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge9.trans hBridge8
  have hInt11 : (1206720782424207298016178715569056873786769525361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1325592958544232637171218059105404664581797340851480430313439283341625609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6987612766963793102453823609945019703741041 : Int) * (2643409307497382839321 : Int) * (1325592958544232637171218059105404664581797340851480430313439283341625609 : Int) = (18471120625379631497156962389967481082574810410218596218296273161 : Int) * 1206720782424207298016178715569056873786769525361 * 1098508435299523450143769 := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogP2 * (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (18471120625379631497156962389967481082574810410218596218296273161) (1325592958544232637171218059105404664581797340851480430313439283341625609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1325592958544232637171218059105404664581797340851480430313439283341625609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1325592958544232637171218059105404664581797340851480430313439283341625609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18471120625379631497156962389967481082574810410218596218296273161 : Int) * 1325592958544232637171218059105404664581797340851480430313439283341625609 = (18471120625379631497156962389967481082574810410218596218296273161 : Int) * 1325592958544232637171218059105404664581797340851480430313439283341625609 := rfl
  have hBridge19 : (q11EdgeS001G016082P02LogP2 * (q11EdgeS001G016082P02LogY ^ 2)) = q11EdgeS001G016082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 2 q11EdgeS001G016082P02LogP2 q11EdgeS001G016082P02LogP3 q11EdgeS001G016082P02LogP2_exact hBridge19
theorem q11EdgeS001G016082P02LogP4_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P02LogP4 := by
  have hBridge1 : q11EdgeS001G016082P02LogP4 = N3.frac (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681) (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321) := rfl
  have hBridge2 : q11EdgeS001G016082P02LogP3 = N3.frac (18471120625379631497156962389967481082574810410218596218296273161) (1325592958544232637171218059105404664581797340851480430313439283341625609) := rfl
  have hBridge3 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt4 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge8 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge10 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge9.trans hBridge8
  have hInt11 : (1325592958544232637171218059105404664581797340851480430313439283341625609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18471120625379631497156962389967481082574810410218596218296273161 : Int) * (2643409307497382839321 : Int) * (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 : Int) = (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681 : Int) * 1325592958544232637171218059105404664581797340851480430313439283341625609 * 1098508435299523450143769 := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogP3 * (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681) (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681 : Int) * 1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 = (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681 : Int) * 1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 := rfl
  have hBridge19 : (q11EdgeS001G016082P02LogP3 * (q11EdgeS001G016082P02LogY ^ 2)) = q11EdgeS001G016082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 3 q11EdgeS001G016082P02LogP3 q11EdgeS001G016082P02LogP4 q11EdgeS001G016082P02LogP3_exact hBridge19
theorem q11EdgeS001G016082P02LogP5_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P02LogP5 := by
  have hBridge1 : q11EdgeS001G016082P02LogP5 = N3.frac (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601) (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849) := rfl
  have hBridge2 : q11EdgeS001G016082P02LogP4 = N3.frac (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681) (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321) := rfl
  have hBridge3 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt4 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge8 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge10 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge9.trans hBridge8
  have hInt11 : (1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48826732181035396729907064709065615013750325147841739207147166296532742901010787763681 : Int) * (2643409307497382839321 : Int) * (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 : Int) = (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601 : Int) * 1456175046734491048964332288296682833910473694307079004891664524602973123596255998342773222180321 * 1098508435299523450143769 := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogP4 * (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601) (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601 : Int) * 1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 = (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601 : Int) * 1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 := rfl
  have hBridge19 : (q11EdgeS001G016082P02LogP4 * (q11EdgeS001G016082P02LogY ^ 2)) = q11EdgeS001G016082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 4 q11EdgeS001G016082P02LogP4 q11EdgeS001G016082P02LogP5 q11EdgeS001G016082P02LogP4_exact hBridge19
theorem q11EdgeS001G016082P02LogP6_exact : (q11EdgeS001G016082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P02LogP6 := by
  have hBridge1 : q11EdgeS001G016082P02LogP6 = N3.frac (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921) (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881) := rfl
  have hBridge2 : q11EdgeS001G016082P02LogP5 = N3.frac (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601) (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849) := rfl
  have hBridge3 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hInt4 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge8 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge10 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge9.trans hBridge8
  have hInt11 : (1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129069038302030955299243128712120148402478474874511227561860093648937039363638907983664924037817579742500601 : Int) * (2643409307497382839321 : Int) * (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 : Int) = (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921 : Int) * 1599620572110516196730495856110644653125929542766705633486476296991183678454746855873354252570343556208443431407092569849 * 1098508435299523450143769 := rfl
  have hBridge15 : (q11EdgeS001G016082P02LogP5 * (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921) (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921 : Int) * 1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 = (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921 : Int) * 1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 := rfl
  have hBridge19 : (q11EdgeS001G016082P02LogP5 * (q11EdgeS001G016082P02LogY ^ 2)) = q11EdgeS001G016082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02LogY ^ 2) 5 q11EdgeS001G016082P02LogP5 q11EdgeS001G016082P02LogP6 q11EdgeS001G016082P02LogP5_exact hBridge19
def q11EdgeS001G016082P02LogPositive : QI := ⟨((1416287720143 : Rat) / 1099511627776), ((1416287720145 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P02LogPositive_exact : logPos q11EdgeS001G016082P02LogArgument q11EdgeS001G016082P02LogK = q11EdgeS001G016082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P02LogArgument q11EdgeS001G016082P02LogK q11EdgeS001G016082P02LogDown q11EdgeS001G016082P02LogUp q11EdgeS001G016082P02LogY q11EdgeS001G016082P02LogH0 q11EdgeS001G016082P02LogP6 q11EdgeS001G016082P02LogPositive
    q11EdgeS001G016082P02LogDown_exact q11EdgeS001G016082P02LogUp_exact q11EdgeS001G016082P02LogY_exact q11EdgeS001G016082P02LogH0_exact q11EdgeS001G016082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02LogDown = N3.frac (498341717499) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082P02LogUp = N3.frac (996683434999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P02LogY = N3.frac (-51414096389) (1048097531387) := rfl
  have hBridge7 : q11EdgeS001G016082P02LogH0 = N3.frac (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132) (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785) := rfl
  have hBridge8 : q11EdgeS001G016082P02LogP6 = N3.frac (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921) (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498341717499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498341717498 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048097531387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048097531386 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51414096389 : Int) * 1 < (0 : Int) * 1048097531387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51414096388 rfl
  have hBridge16 : q11EdgeS001G016082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082P02LogY) = N3.frac (51414096389) (1048097531387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51414096389) (1048097531387))
  have hInt18 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51414096389 : Int) * (5547137615495034495397937910013322056723242106780028302260667054287983744548869019333488179101498263135045506371131318469132 : Int) * (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) = (-285201068046109323497269556617262148498468495174571805552577962532599092006700705080947865775916527115141314988466659214748608569164348 : Int) * 1048097531387 * 5542685282362938621671168141423383723081345865686635020030640369074451445845697855601172485156240422262256489825575754526785 := rfl
  have hBridge22 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0) = N3.frac (-285201068046109323497269556617262148498468495174571805552577962532599092006700705080947865775916527115141314988466659214748608569164348) (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-285201068046109323497269556617262148498468495174571805552577962532599092006700705080947865775916527115141314988466659214748608569164348 : Int) * (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) = (-570402136092218646994539113234524296996936990349143611105155925065198184013401410161895731551833054230282629976933318429497217138328696 : Int) * 1 * 5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) = N3.frac (-570402136092218646994539113234524296996936990349143611105155925065198184013401410161895731551833054230282629976933318429497217138328696) (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1841713514776247560752986866998982397370544241604290827438768139512392194600792319079588059593944421740918654738389023286106978646829028918505944817573091947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51414096389 : Int) * (341182297157324828979215313800988902550466559788565262119686043320302886058139710783586727230518125264946243929066787981928931921 : Int) * (1841713514776247560752986866998982397370544241604290827438768139512392194600792319079588059593944421740918654738389023286106978646829028918505944817573091947 : Int) = (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * 1048097531387 * 1757196691742051666992060562227443086867193246910422347788580651582711802455608352663190871607243156866968664799642725242375600995504750724620881 := rfl
  have hBridge32 : ((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) = N3.frac (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269) (1841713514776247560752986866998982397370544241604290827438768139512392194600792319079588059593944421740918654738389023286106978646829028918505944817573091947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048097531387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51414096389 : Int) * (-51414096389 : Int) * (1098508435299523450143769 : Int) = (2643409307497382839321 : Int) * 1048097531387 * 1048097531387 := rfl
  have hBridge37 : (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) = N3.frac (2643409307497382839321) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082P02LogY ^ 2) = (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogY) := pow_two q11EdgeS001G016082P02LogY
  have hBridge39 : (q11EdgeS001G016082P02LogY ^ 2) = N3.frac (2643409307497382839321) (1098508435299523450143769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1098508435299523450143769 - (2643409307497382839321 : Int) * 1) * (1098508435299523450143769 : Int) = (1095865025992026067304448 : Int) * 1 * 1098508435299523450143769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2)) = N3.frac (1095865025992026067304448) (1098508435299523450143769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1841713514776247560752986866998982397370544241604290827438768139512392194600792319079588059593944421740918654738389023286106978646829028918505944817573091947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1098508435299523450143769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1837281684769065308658924567679664605629589710203116204119113693521432247143084574191840444188795945329322637991133828519152450131755875633666133992065204224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1095865025992026067304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * 1098508435299523450143769 * (1837281684769065308658924567679664605629589710203116204119113693521432247143084574191840444188795945329322637991133828519152450131755875633666133992065204224 : Int) = (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * 1841713514776247560752986866998982397370544241604290827438768139512392194600792319079588059593944421740918654738389023286106978646829028918505944817573091947 * (1095865025992026067304448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))) = N3.frac (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269) (1837281684769065308658924567679664605629589710203116204119113693521432247143084574191840444188795945329322637991133828519152450131755875633666133992065204224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1837281684769065308658924567679664605629589710203116204119113693521432247143084574191840444188795945329322637991133828519152450131755875633666133992065204224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * (918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 : Int) = (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * 1 * 1837281684769065308658924567679664605629589710203116204119113693521432247143084574191840444188795945329322637991133828519152450131755875633666133992065204224 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2)))) = N3.frac (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269) (918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G016082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G016082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G016082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996683434999 : Int) * 549755813888 - (498341717499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G016082P02LogUp - q11EdgeS001G016082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996683434998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498341717499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (996683434998 : Int) = (1 : Int) * 1099511627776 * (498341717499 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082P02LogUp - q11EdgeS001G016082P02LogDown) / q11EdgeS001G016082P02LogDown) = N3.frac (1) (996683434998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-570402136092218646994539113234524296996936990349143611105155925065198184013401410161895731551833054230282629976933318429497217138328696 : Int) * 918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 - (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * 5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795) * (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) = (-104180625282434416551150500568427334839559366118712967610503623322076180272856352106186165201650665089962975675550158213769724809926389942800331472141859065663 : Int) * 5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 * 918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) = N3.frac (-104180625282434416551150500568427334839559366118712967610503623322076180272856352106186165201650665089962975675550158213769724809926389942800331472141859065663) (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104180625282434416551150500568427334839559366118712967610503623322076180272856352106186165201650665089962975675550158213769724809926389942800331472141859065663 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360) * (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 : Int) = (130340530439562369223818156207580993546262449690780884704583543266514210094289155825299467341499795034975061597458788740497963437759550880763274581045457208380384226128030449 : Int) * 1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogK : Rat) * L2.lo)) = N3.frac (130340530439562369223818156207580993546262449690780884704583543266514210094289155825299467341499795034975061597458788740497963437759550880763274581045457208380384226128030449) (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-570402136092218646994539113234524296996936990349143611105155925065198184013401410161895731551833054230282629976933318429497217138328696 : Int) * 918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 + (17541579512267139454520316621348925399249015641890525846638588685688082184468079348255910712970909914783522348272545916121520895934112933269 : Int) * 5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795) * (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) = (-104180625282434376030101827231335194897627970802695295345277490554961474537716488166716319080387370618809228712748255063833100300345323702087061864340983214273 : Int) * 5809274761699653019552551669498449376557995814815700634212977467927719138402068838969868472515043487570933504890405830535483248869700795 * 918640842384532654329462283839832302814794855101558102059556846760716123571542287095920222094397972664661318995566914259576225065877937816833066996032602112 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) = N3.frac (-104180625282434376030101827231335194897627970802695295345277490554961474537716488166716319080387370618809228712748255063833100300345323702087061864340983214273) (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996683434998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-104180625282434376030101827231335194897627970802695295345277490554961474537716488166716319080387370618809228712748255063833100300345323702087061864340983214273 : Int) * 996683434998 + (1 : Int) * 1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360) * (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) = (-104180625281369815171862757232678091624077206395440759619541456144667236802312351949487084590270409534270622349137164210128782471809105303305144258801561333953 : Int) * 1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 * 996683434998 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogUp - q11EdgeS001G016082P02LogDown) / q11EdgeS001G016082P02LogDown)) = N3.frac (-104180625281369815171862757232678091624077206395440759619541456144667236802312351949487084590270409534270622349137164210128782471809105303305144258801561333953) (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-104180625281369815171862757232678091624077206395440759619541456144667236802312351949487084590270409534270622349137164210128782471809105303305144258801561333953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360) * (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 : Int) = (130340530439663897523284270602880667928184524733404616375961139482019194252452376848164413216365376379473116963922550386816047199451316113939964519899910845319135864994534671 : Int) * 1061030172954135215750528937835006309751088057642299607878788158008627122725131341595787856519029658427683823439879785969810539951089018178442192380417655439360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogUp - q11EdgeS001G016082P02LogDown) / q11EdgeS001G016082P02LogDown)) + ((q11EdgeS001G016082P02LogK : Rat) * L2.hi)) = N3.frac (130340530439663897523284270602880667928184524733404616375961139482019194252452376848164413216365376379473116963922550386816047199451316113939964519899910845319135864994534671) (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416287720143 : Int) * 101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 ≤ (130340530439562369223818156207580993546262449690780884704583543266514210094289155825299467341499795034975061597458788740497963437759550880763274581045457208380384226128030449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19331143250952151252636410044225490245483666441338823785130551292545793389644187750301222897201259096518582179447328657933435037659955287166052229887841058344828760882151424 rfl
  have hInt115 : (130340530439562369223818156207580993546262449690780884704583543266514210094289155825299467341499795034975061597458788740497963437759550880763274581045457208380384226128030449 : Int) * 1099511627776 < ((1416287720143 : Int)+1) * 101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81856579236891859648865144238440364184818768255077993677675021027307714865850057931059771109816797623040498272506538870010227601108147184990681510004894941655171239117848575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogK : Rat) * L2.lo))) = N3.frac (1416287720143) 1099511627776 := root129_rdn_cert (1416287720143 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416287720145 : Int)-1) * 101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 < (130340530439663897523284270602880667928184524733404616375961139482019194252452376848164413216365376379473116963922550386816047199451316113939964519899910845319135864994534671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29774966574424770880905758751467073518025023628747929570267400555828470279650295952531978175778680024102270386767335012815835503838406904511545587645241121842593454878621695 rfl
  have hInt119 : (130340530439663897523284270602880667928184524733404616375961139482019194252452376848164413216365376379473116963922550386816047199451316113939964519899910845319135864994534671 : Int) * 1099511627776 ≤ (1416287720145 : Int) * 101187722487844010901501554282665854430302434696416817462805572319853508255494245681360994007018056719559080451953867527943662638768102472156733739892736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71412755913419240020595795531198780912277411067668887892538171764025037975843949728829015831239376695456810065186532515127827134929695567645188152247494878157406545121378304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogUp - q11EdgeS001G016082P02LogDown) / q11EdgeS001G016082P02LogDown)) + ((q11EdgeS001G016082P02LogK : Rat) * L2.hi))) = N3.frac (1416287720145) 1099511627776 := root129_rup_cert (1416287720145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082P02LogPositive.lo = N3.frac (1416287720143) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G016082P02LogPositive.hi = N3.frac (1416287720145) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416287720143 : Int) * 1099511627776 = (1416287720143 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogK : Rat) * L2.lo))) = q11EdgeS001G016082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416287720145 : Int) * 1099511627776 = (1416287720145 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082P02LogY * q11EdgeS001G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P02LogY) * q11EdgeS001G016082P02LogP6) / ((1 : Rat) - (q11EdgeS001G016082P02LogY ^ 2))))) + ((q11EdgeS001G016082P02LogUp - q11EdgeS001G016082P02LogDown) / q11EdgeS001G016082P02LogDown)) + ((q11EdgeS001G016082P02LogK : Rat) * L2.hi))) = q11EdgeS001G016082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082P02LogValue : QI := ⟨((1416287720143 : Rat) / 1099511627776), ((1416287720145 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P02LogValue_exact : logI q11EdgeS001G016082P02LogArgument = q11EdgeS001G016082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P02LogArgument q11EdgeS001G016082P02LogK q11EdgeS001G016082P02LogPositive q11EdgeS001G016082P02LogValue q11EdgeS001G016082P02LogK_exact q11EdgeS001G016082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02LogArgument = N3.frac (22214120115250064560337653000342274519561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (22214120115250064560337653000342274519561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22214120115250064560337653000342274519560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P02LogPositive.lo = N3.frac (1416287720143) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082P02LogPositive.hi = N3.frac (1416287720145) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082P02LogValue.lo = N3.frac (1416287720143) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082P02LogValue.hi = N3.frac (1416287720145) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416287720143 : Int) * 1099511627776 = (1416287720143 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082P02LogPositive.lo = q11EdgeS001G016082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416287720145 : Int) * 1099511627776 = (1416287720145 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082P02LogPositive.hi = q11EdgeS001G016082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P02AtanMagnitude : Rat := ((148841988055034211581 : Rat) / 7757751418750000000)
def q11EdgeS001G016082P02AtanReduced : Rat := ((7757751418750000000 : Rat) / 148841988055034211581)
def q11EdgeS001G016082P02AtanRatio : Rat := ((7757751418750000000 : Rat) / 148841988055034211581)
def q11EdgeS001G016082P02AtanDown : Rat := ((57307336469 : Rat) / 1099511627776)
def q11EdgeS001G016082P02AtanUp : Rat := ((28653668235 : Rat) / 549755813888)
def q11EdgeS001G016082P02AtanIndex : Nat := 0
theorem q11EdgeS001G016082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P02AtanArgument = q11EdgeS001G016082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P02AtanArgument = N3.frac (148841988055034211581) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (148841988055034211581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148841988055034211581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P02AtanMagnitude = N3.frac (148841988055034211581) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148841988055034211581 : Int) * 7757751418750000000 = (148841988055034211581 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082P02AtanArgument = q11EdgeS001G016082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P02AtanMagnitude = q11EdgeS001G016082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P02AtanMagnitude = N3.frac (148841988055034211581) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (148841988055034211581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141084236636284211580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (148841988055034211581 : Int) = (7757751418750000000 : Int) * 1 * (148841988055034211581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P02AtanMagnitude) = N3.frac (7757751418750000000) (148841988055034211581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P02AtanReduced = N3.frac (7757751418750000000) (148841988055034211581) := rfl
  have hInt14 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 148841988055034211581 = (7757751418750000000 : Int) * 148841988055034211581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P02AtanMagnitude) = q11EdgeS001G016082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P02AtanIndex_exact : atIdx q11EdgeS001G016082P02AtanReduced = q11EdgeS001G016082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P02AtanReduced = N3.frac (7757751418750000000) (148841988055034211581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148841988055034211581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148841988055034211580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 148841988055034211581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86779976705034211580 rfl
  have hBridge13 : q11EdgeS001G016082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P02AtanIndex]
theorem q11EdgeS001G016082P02AtanRatio_exact : (q11EdgeS001G016082P02AtanReduced - (q11EdgeS001G016082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P02AtanReduced * ((q11EdgeS001G016082P02AtanIndex : Rat) / 4)) = q11EdgeS001G016082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P02AtanReduced = N3.frac (7757751418750000000) (148841988055034211581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 148841988055034211581) * (148841988055034211581 : Int) = (7757751418750000000 : Int) * 148841988055034211581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P02AtanReduced - ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (148841988055034211581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148841988055034211581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P02AtanReduced * ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P02AtanReduced * ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (148841988055034211581 : Int) = (7757751418750000000 : Int) * 148841988055034211581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P02AtanReduced - ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P02AtanReduced * ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (148841988055034211581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P02AtanRatio = N3.frac (7757751418750000000) (148841988055034211581) := rfl
  have hInt35 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148841988055034211581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 148841988055034211581 = (7757751418750000000 : Int) * 148841988055034211581 := rfl
  have hBridge38 : ((q11EdgeS001G016082P02AtanReduced - ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P02AtanReduced * ((q11EdgeS001G016082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P02AtanDown_exact : rdn q11EdgeS001G016082P02AtanRatio = q11EdgeS001G016082P02AtanDown := by
  have hBridge1 : q11EdgeS001G016082P02AtanRatio = N3.frac (7757751418750000000) (148841988055034211581) := rfl
  have hInt2 : 0 < (148841988055034211581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57307336469 : Int) * 148841988055034211581 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126661454821496552511 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((57307336469 : Int)+1) * 148841988055034211581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22180533233537659069 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P02AtanRatio) = N3.frac (57307336469) 1099511627776 := root129_rdn_cert (57307336469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57307336469 : Int) * 1099511627776 = (57307336469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P02AtanRatio) = q11EdgeS001G016082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P02AtanUp_exact : rup q11EdgeS001G016082P02AtanRatio = q11EdgeS001G016082P02AtanUp := by
  have hBridge1 : q11EdgeS001G016082P02AtanRatio = N3.frac (7757751418750000000) (148841988055034211581) := rfl
  have hInt2 : 0 < (148841988055034211581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57307336470 : Int)-1) * 148841988055034211581 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126661454821496552510 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (57307336470 : Int) * 148841988055034211581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22180533233537659070 rfl
  have hBridge5 : (rup q11EdgeS001G016082P02AtanRatio) = N3.frac (57307336470) 1099511627776 := root129_rup_cert (57307336470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P02AtanUp = N3.frac (28653668235) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57307336470 : Int) * 549755813888 = (28653668235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P02AtanRatio) = q11EdgeS001G016082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P02AtanH0 : Rat := ((8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G016082P02AtanH1 : Rat := ((2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G016082P02AtanH2 : Rat := ((1222054142238069161284760604083581585201023231923878059442792473912368354893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G016082P02AtanH3 : Rat := ((144383630752019198120917428203346310702457133688975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082P02AtanH4 : Rat := ((13268626838442380325276287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P02AtanP1 : Rat := ((3284130813171177387961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082P02AtanP2 : Rat := ((10785515198020378837612452382735150707737521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082P02AtanP3 : Rat := ((35421042797744759061946974350105958637963643983344762356773384681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082P02AtanP4 : Rat := ((116327338086728571729573773713104996238178118302693114687192261697537022018698631225441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082P02AtanP5 : Rat := ((382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082P02AtanP6 : Rat := ((1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082P02AtanH6_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 6 0 = q11EdgeS001G016082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P02AtanH5_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 5 1 = q11EdgeS001G016082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3284130813171177387961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH6)) = q11EdgeS001G016082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P02AtanDown ^ 2) 5 0 q11EdgeS001G016082P02AtanH6 q11EdgeS001G016082P02AtanH5 q11EdgeS001G016082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_65b7d75f12132561 : q11EdgeS001G016082P02AtanH4 = N3.frac (13268626838442380325276287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanH4_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 4 2 = q11EdgeS001G016082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH4 = N3.frac (13268626838442380325276287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65b7d75f12132561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3284130813171177387961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3284130813171177387961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH5) = N3.frac (-3284130813171177387961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3284130813171177387961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268626838442380325276287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH5)) = N3.frac (13268626838442380325276287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268626838442380325276287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268626838442380325276287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH5)) = q11EdgeS001G016082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P02AtanDown ^ 2) 4 1 q11EdgeS001G016082P02AtanH5 q11EdgeS001G016082P02AtanH4 q11EdgeS001G016082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cebd7d1053c9c19a : q11EdgeS001G016082P02AtanH3 = N3.frac (144383630752019198120917428203346310702457133688975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanH3_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 3 3 = q11EdgeS001G016082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH3 = N3.frac (144383630752019198120917428203346310702457133688975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cebd7d1053c9c19a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P02AtanH4 = N3.frac (13268626838442380325276287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65b7d75f12132561
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3284130813171177387961 : Int) * (13268626838442380325276287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43575906248598683035338605080815463354312580807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH4) = N3.frac (-43575906248598683035338605080815463354312580807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43575906248598683035338605080815463354312580807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144383630752019198120917428203346310702457133688975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH4)) = N3.frac (144383630752019198120917428203346310702457133688975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144383630752019198120917428203346310702457133688975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144383630752019198120917428203346310702457133688975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH4)) = q11EdgeS001G016082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P02AtanDown ^ 2) 3 2 q11EdgeS001G016082P02AtanH4 q11EdgeS001G016082P02AtanH3 q11EdgeS001G016082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c379c446bad307c3 : q11EdgeS001G016082P02AtanH2 = N3.frac (1222054142238069161284760604083581585201023231923878059442792473912368354893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanH2_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 2 4 = q11EdgeS001G016082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH2 = N3.frac (1222054142238069161284760604083581585201023231923878059442792473912368354893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c379c446bad307c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P02AtanH3 = N3.frac (144383630752019198120917428203346310702457133688975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cebd7d1053c9c19a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3284130813171177387961 : Int) * (144383630752019198120917428203346310702457133688975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-474174730670235823292912786252189253484621722185175707096124716683429975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH3) = N3.frac (-474174730670235823292912786252189253484621722185175707096124716683429975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-474174730670235823292912786252189253484621722185175707096124716683429975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222054142238069161284760604083581585201023231923878059442792473912368354893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH3)) = N3.frac (1222054142238069161284760604083581585201023231923878059442792473912368354893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222054142238069161284760604083581585201023231923878059442792473912368354893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222054142238069161284760604083581585201023231923878059442792473912368354893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH3)) = q11EdgeS001G016082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P02AtanDown ^ 2) 2 3 q11EdgeS001G016082P02AtanH3 q11EdgeS001G016082P02AtanH2 q11EdgeS001G016082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3a9c5e96fbbacd5 : q11EdgeS001G016082P02AtanH1 = N3.frac (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanH1_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 1 5 = q11EdgeS001G016082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH1 = N3.frac (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3a9c5e96fbbacd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P02AtanH2 = N3.frac (1222054142238069161284760604083581585201023231923878059442792473912368354893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c379c446bad307c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3284130813171177387961 : Int) * (1222054142238069161284760604083581585201023231923878059442792473912368354893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4013385663887515750215582008844175258480289160970404135415928129341002282902329067410858393643173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH2) = N3.frac (-4013385663887515750215582008844175258480289160970404135415928129341002282902329067410858393643173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4013385663887515750215582008844175258480289160970404135415928129341002282902329067410858393643173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH2)) = N3.frac (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH2)) = q11EdgeS001G016082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P02AtanDown ^ 2) 1 4 q11EdgeS001G016082P02AtanH2 q11EdgeS001G016082P02AtanH1 q11EdgeS001G016082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f408504fe3e09084 : q11EdgeS001G016082P02AtanH0 = N3.frac (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanH0_exact : hsum (-q11EdgeS001G016082P02AtanDown ^ 2) 0 6 = q11EdgeS001G016082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge8 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (-3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P02AtanH0 = N3.frac (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f408504fe3e09084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P02AtanH1 = N3.frac (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3a9c5e96fbbacd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3284130813171177387961 : Int) * (2463051640824763629416034488616988517107643434160963545153417128905322780993737506209110352018102107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8088983788064433715096350250146420711832535921673574346135879622570267929911873289095214570591679392498986934664850533827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH1) = N3.frac (-8088983788064433715096350250146420711832535921673574346135879622570267929911873289095214570591679392498986934664850533827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8088983788064433715096350250146420711832535921673574346135879622570267929911873289095214570591679392498986934664850533827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH1)) = N3.frac (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P02AtanDown ^ 2)) * q11EdgeS001G016082P02AtanH1)) = q11EdgeS001G016082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P02AtanDown ^ 2) 0 5 q11EdgeS001G016082P02AtanH1 q11EdgeS001G016082P02AtanH0 q11EdgeS001G016082P02AtanH1_exact hBridge33
theorem q11EdgeS001G016082P02AtanP0_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_97f095a86129929a : q11EdgeS001G016082P02AtanP1 = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanP1_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP1 = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97f095a86129929a
  have hBridge2 : q11EdgeS001G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge10 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3284130813171177387961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02AtanP0 * (q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3284130813171177387961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3284130813171177387961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P02AtanP0 * (q11EdgeS001G016082P02AtanDown ^ 2)) = q11EdgeS001G016082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02AtanDown ^ 2) 0 q11EdgeS001G016082P02AtanP0 q11EdgeS001G016082P02AtanP1 q11EdgeS001G016082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02c105c7623c0242 : q11EdgeS001G016082P02AtanP2 = N3.frac (10785515198020378837612452382735150707737521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanP2_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP2 = N3.frac (10785515198020378837612452382735150707737521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02c105c7623c0242
  have hBridge2 : q11EdgeS001G016082P02AtanP1 = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97f095a86129929a
  have hBridge3 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge10 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3284130813171177387961 : Int) * (3284130813171177387961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10785515198020378837612452382735150707737521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02AtanP1 * (q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (10785515198020378837612452382735150707737521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10785515198020378837612452382735150707737521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10785515198020378837612452382735150707737521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P02AtanP1 * (q11EdgeS001G016082P02AtanDown ^ 2)) = q11EdgeS001G016082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02AtanDown ^ 2) 1 q11EdgeS001G016082P02AtanP1 q11EdgeS001G016082P02AtanP2 q11EdgeS001G016082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31589b1d0f37e5ba : q11EdgeS001G016082P02AtanP3 = N3.frac (35421042797744759061946974350105958637963643983344762356773384681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanP3_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP3 = N3.frac (35421042797744759061946974350105958637963643983344762356773384681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31589b1d0f37e5ba
  have hBridge2 : q11EdgeS001G016082P02AtanP2 = N3.frac (10785515198020378837612452382735150707737521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02c105c7623c0242
  have hBridge3 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge10 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10785515198020378837612452382735150707737521 : Int) * (3284130813171177387961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (35421042797744759061946974350105958637963643983344762356773384681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02AtanP2 * (q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (35421042797744759061946974350105958637963643983344762356773384681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35421042797744759061946974350105958637963643983344762356773384681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (35421042797744759061946974350105958637963643983344762356773384681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P02AtanP2 * (q11EdgeS001G016082P02AtanDown ^ 2)) = q11EdgeS001G016082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02AtanDown ^ 2) 2 q11EdgeS001G016082P02AtanP2 q11EdgeS001G016082P02AtanP3 q11EdgeS001G016082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_86a632fd7252732a : q11EdgeS001G016082P02AtanP4 = N3.frac (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanP4_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP4 = N3.frac (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86a632fd7252732a
  have hBridge2 : q11EdgeS001G016082P02AtanP3 = N3.frac (35421042797744759061946974350105958637963643983344762356773384681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31589b1d0f37e5ba
  have hBridge3 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge10 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35421042797744759061946974350105958637963643983344762356773384681 : Int) * (3284130813171177387961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02AtanP3 * (q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P02AtanP3 * (q11EdgeS001G016082P02AtanDown ^ 2)) = q11EdgeS001G016082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02AtanDown ^ 2) 3 q11EdgeS001G016082P02AtanP3 q11EdgeS001G016082P02AtanP4 q11EdgeS001G016082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce0e2115adcc7368 : q11EdgeS001G016082P02AtanP5 = N3.frac (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanP5_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP5 = N3.frac (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0e2115adcc7368
  have hBridge2 : q11EdgeS001G016082P02AtanP4 = N3.frac (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86a632fd7252732a
  have hBridge3 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge10 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116327338086728571729573773713104996238178118302693114687192261697537022018698631225441 : Int) * (3284130813171177387961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02AtanP4 * (q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P02AtanP4 * (q11EdgeS001G016082P02AtanDown ^ 2)) = q11EdgeS001G016082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02AtanDown ^ 2) 4 q11EdgeS001G016082P02AtanP4 q11EdgeS001G016082P02AtanP5 q11EdgeS001G016082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e694927bb6c44f2 : q11EdgeS001G016082P02AtanP6 = N3.frac (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanP6_exact : (q11EdgeS001G016082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P02AtanP6 = N3.frac (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e694927bb6c44f2
  have hBridge2 : q11EdgeS001G016082P02AtanP5 = N3.frac (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0e2115adcc7368
  have hBridge3 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57307336469 : Int) * (57307336469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3284130813171177387961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P02AtanDown ^ 2) = (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanDown) := pow_two q11EdgeS001G016082P02AtanDown
  have hBridge10 : (q11EdgeS001G016082P02AtanDown ^ 2) = N3.frac (3284130813171177387961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382034195424806378666716281796154206690108842751223780143672017219973997158263972224650112607149982910315801 : Int) * (3284130813171177387961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P02AtanP5 * (q11EdgeS001G016082P02AtanDown ^ 2)) = N3.frac (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P02AtanP5 * (q11EdgeS001G016082P02AtanDown ^ 2)) = q11EdgeS001G016082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P02AtanDown ^ 2) 5 q11EdgeS001G016082P02AtanP5 q11EdgeS001G016082P02AtanP6 q11EdgeS001G016082P02AtanP5_exact hBridge19
def q11EdgeS001G016082P02AtanSeries : QI := ⟨((8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Rat) / (45045 * 2 ^ 520)), ((8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082P02AtanShifted : QI := ⟨((8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Rat) / (45045 * 2 ^ 520)), ((8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082P02AtanPositive : QI := ⟨((4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G016082P02AtanValue : QI := ⟨((1669853298407 : Rat) / 1099511627776), ((1669853298409 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5b9c2ed3319875d4 : q11EdgeS001G016082P02AtanSeries.lo = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_258a3ee3ccacd271 : q11EdgeS001G016082P02AtanSeries.hi = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanSeries_exact : atser q11EdgeS001G016082P02AtanRatio = q11EdgeS001G016082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P02AtanRatio q11EdgeS001G016082P02AtanDown q11EdgeS001G016082P02AtanUp q11EdgeS001G016082P02AtanH0 q11EdgeS001G016082P02AtanP6 q11EdgeS001G016082P02AtanSeries
    q11EdgeS001G016082P02AtanDown_exact q11EdgeS001G016082P02AtanUp_exact q11EdgeS001G016082P02AtanH0_exact q11EdgeS001G016082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02AtanDown = N3.frac (57307336469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P02AtanUp = N3.frac (28653668235) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P02AtanH0 = N3.frac (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f408504fe3e09084
  have hBridge7 : q11EdgeS001G016082P02AtanP6 = N3.frac (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e694927bb6c44f2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57307336469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57307336469 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57307336469 : Int) * (8939406843783073829442663580740289723840598036231585897612098790790773742358442866102625934545085906532905503950905214014013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (512293595829957932790939040565056131308676242584504145839931929049114909434185602930655899115420808496191100935096533956627497071940097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanH0) = N3.frac (512293595829957932790939040565056131308676242584504145839931929049114909434185602930655899115420808496191100935096533956627497071940097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57307336469 : Int) * (1254650272879665868422909371259880981977492883359440652905113814339165516337032110360641656447808883561427987432029860736805471761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) = N3.frac (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) / (13 : Rat)) = N3.frac (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((512293595829957932790939040565056131308676242584504145839931929049114909434185602930655899115420808496191100935096533956627497071940097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanH0) - ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) / (13 : Rat))) = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((512293595829957932790939040565056131308676242584504145839931929049114909434185602930655899115420808496191100935096533956627497071940097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (71900665338837677470006749726683237875078309651732436563670399689074555129408415553294432340792087028061996705880838496899323422407904951909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8051224417886747341547575862390117370111008836876937658736251010569117490569242796598188275084183155423972538092781517151760624969683403743594834638625881572621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanH0) + ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) / (13 : Rat))) = N3.frac (8051224417886747341547575862390117370111008836876937658736251010569117490569242796598188275084183155423972538092781517151760624969683403743594834638625881572621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28653668235 : Int) * 1099511627776 - (57307336469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082P02AtanUp - q11EdgeS001G016082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8051224417886747341547575862390117370111008836876937658736251010569117490569242796598188275084183155423972538092781517151760624969683403743594834638625881572621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanH0) + ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P02AtanUp - q11EdgeS001G016082P02AtanDown)) = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P02AtanSeries.lo = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b9c2ed3319875d4
  have hBridge52 : q11EdgeS001G016082P02AtanSeries.hi = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_258a3ee3ccacd271
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanH0) - ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) / (13 : Rat))) = q11EdgeS001G016082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanH0) + ((q11EdgeS001G016082P02AtanDown * q11EdgeS001G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P02AtanUp - q11EdgeS001G016082P02AtanDown)) = q11EdgeS001G016082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_08ce728be58cdc35 : q11EdgeS001G016082P02AtanShifted.lo = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc83eb6cff40cad7 : q11EdgeS001G016082P02AtanShifted.hi = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanShifted_exact : atanS q11EdgeS001G016082P02AtanReduced = q11EdgeS001G016082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P02AtanReduced q11EdgeS001G016082P02AtanRatio q11EdgeS001G016082P02AtanIndex q11EdgeS001G016082P02AtanSeries q11EdgeS001G016082P02AtanShifted
    q11EdgeS001G016082P02AtanIndex_exact q11EdgeS001G016082P02AtanRatio_exact q11EdgeS001G016082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02AtanSeries.lo = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b9c2ed3319875d4
  have hBridge5 : q11EdgeS001G016082P02AtanSeries.hi = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_258a3ee3ccacd271
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P02AtanSeries.lo) = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P02AtanSeries.hi) = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P02AtanShifted.lo = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ce728be58cdc35
  have hBridge17 : q11EdgeS001G016082P02AtanShifted.hi = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc83eb6cff40cad7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P02AtanSeries.lo) = q11EdgeS001G016082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P02AtanSeries.hi) = q11EdgeS001G016082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6c86d547f6fd9230 : q11EdgeS001G016082P02AtanPositive.lo = N3.frac (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94bd9387aa5ea375 : q11EdgeS001G016082P02AtanPositive.hi = N3.frac (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P02AtanPositive_exact : atanP q11EdgeS001G016082P02AtanMagnitude = q11EdgeS001G016082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P02AtanMagnitude q11EdgeS001G016082P02AtanReduced q11EdgeS001G016082P02AtanShifted q11EdgeS001G016082P02AtanPositive
    q11EdgeS001G016082P02AtanReduced_exact q11EdgeS001G016082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02AtanMagnitude = N3.frac (148841988055034211581) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (148841988055034211581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141084236636284211580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P02AtanShifted.lo = N3.frac (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ce728be58cdc35
  have hBridge24 : q11EdgeS001G016082P02AtanShifted.hi = N3.frac (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc83eb6cff40cad7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8051224418027366504996559732452701417327042013119383262072594636059568215815567666573324617442502343836467533933675921264124386298008857808068375450247722550541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P02AtanShifted.hi) = N3.frac (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8051224417886746843275965064245012502964233230962099184443565124063332104333372951311521228283863371093556416403618412682123453215472620231283517351844564843251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P02AtanShifted.lo) = N3.frac (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P02AtanPositive.lo = N3.frac (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c86d547f6fd9230
  have hBridge46 : q11EdgeS001G016082P02AtanPositive.hi = N3.frac (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94bd9387aa5ea375
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P02AtanShifted.hi) = q11EdgeS001G016082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P02AtanShifted.lo) = q11EdgeS001G016082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P02AtanValue_exact : atanI q11EdgeS001G016082P02AtanArgument = q11EdgeS001G016082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P02AtanArgument q11EdgeS001G016082P02AtanMagnitude q11EdgeS001G016082P02AtanPositive q11EdgeS001G016082P02AtanValue
    q11EdgeS001G016082P02AtanMagnitude_exact q11EdgeS001G016082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02AtanArgument = N3.frac (148841988055034211581) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (148841988055034211581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148841988055034211581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P02AtanPositive.lo = N3.frac (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c86d547f6fd9230
  have hBridge10 : q11EdgeS001G016082P02AtanPositive.hi = N3.frac (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94bd9387aa5ea375
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1669853298407 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1589726924314730048169004260220707535362732686928639740927324238724740786830818674464638707207012656551773884020625285346492346015208208510741506487902418880112748749737951232 rfl
  have hInt13 : (4478709676830188251179443279015983183029276416967305278044982867692396046349491301236799073881360405938882233830291216697290052642841941050108415081257509501484821928606936807 : Int) * 1099511627776 < ((1669853298407 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1359270674338904162525878337651276540869240132351557327918172954793066150350152632029699318969394398625459929709893582625711480406979942091002164017366419519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P02AtanPositive.lo) = N3.frac (1669853298407) 1099511627776 := root129_rdn_cert (1669853298407 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1669853298409 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1589737390040067083700896368782711656615090273950028199013919360919892746121080285486254760169715977322472805493165619092314774325308552774400884263531046585878453218101428223 rfl
  have hInt17 : (4478709676832870358389481591827055479188852987209115837724181777351469381842533841435303242790414351764698633691894868881860016364100283329590117084202861068917864316777812249 : Int) * 1099511627776 ≤ (1669853298409 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1359260208613567126993986229089272419616882545330168869831577832597914191059891021008083266006691077854761008237353248879889052096879597827342786241737791814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G016082P02AtanPositive.hi) = N3.frac (1669853298409) 1099511627776 := root129_rup_cert (1669853298409 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P02AtanValue.lo = N3.frac (1669853298407) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P02AtanValue.hi = N3.frac (1669853298409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669853298407 : Int) * 1099511627776 = (1669853298407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P02AtanPositive.lo) = q11EdgeS001G016082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669853298409 : Int) * 1099511627776 = (1669853298409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P02AtanPositive.hi) = q11EdgeS001G016082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P02 : EV := ⟨⟨((-578721763217 : Rat) / 1099511627776), ((-289360881607 : Rat) / 549755813888)⟩, ⟨((1416287720143 : Rat) / 2199023255552), ((1416287720145 : Rat) / 2199023255552)⟩, ⟨((1669853298407 : Rat) / 1099511627776), ((1669853298409 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P02AtU_exact : edge q11EdgeS001G016082P02U q11EdgeS001G016082Y = q11EdgeS001G016082P02 := by
  refine q11Edge082_exact q11EdgeS001G016082P02U q11EdgeS001G016082Y q11EdgeS001G016082P02LogArgument q11EdgeS001G016082P02AtanArgument q11EdgeS001G016082P02LogValue q11EdgeS001G016082P02AtanValue q11EdgeS001G016082P02
    q11EdgeS001G016082P02LogArgument_exact q11EdgeS001G016082P02AtanArgument_exact q11EdgeS001G016082P02LogValue_exact q11EdgeS001G016082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P02U = N3.frac (148841988055034211581) (78271896254945845000) := rfl
  have hBridge5 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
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
  have hInt17 : 0 < (78271896254945845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78271896254945844999 rfl
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (148841988055034211581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148841988055034211581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P02LogValue.lo = N3.frac (1416287720143) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082P02LogValue.hi = N3.frac (1416287720145) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416287720143 : Int) * (2199023255552 : Int) = (1416287720143 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) = N3.frac (1416287720143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416287720145 : Int) * (2199023255552 : Int) = (1416287720145 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) = N3.frac (1416287720145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P02AtanValue.lo = N3.frac (1669853298407) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P02AtanValue.hi = N3.frac (1669853298409) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416287720143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782735535409 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782735535409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148841988055034211581 : Int) * (-782735535409 : Int) * (172121720120779408653355581440000 : Int) = (-116503913211597186159666223371629 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116503913211597186159666223371629) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1669853298407 : Int) * (1075760750754871304083472384 : Int) = (161928834935265892061640625 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.lo) = N3.frac (161928834935265892061640625) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116503913211597186159666223371629 : Int) * 1075760750754871304083472384 + (161928834935265892061640625 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-90595299621954643429803723371629 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.lo)) = N3.frac (-90595299621954643429803723371629) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416287720145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782735535407 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782735535407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148841988055034211581 : Int) * (-782735535407 : Int) * (172121720120779408653355581440000 : Int) = (-116503913211299502183556154948467 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) - (1 : Rat))) = N3.frac (-116503913211299502183556154948467) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1669853298409 : Int) * (1075760750754871304083472384 : Int) = (161928834935459835847109375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.hi) = N3.frac (161928834935459835847109375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-116503913211299502183556154948467 : Int) * 1075760750754871304083472384 + (161928834935459835847109375 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-90595299621625928448018654948467 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.hi)) = N3.frac (-90595299621625928448018654948467) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-578721763217 : Int) * 172121720120779408653355581440000 ≤ (-90595299621954643429803723371629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50658151831374158099623125712896 rfl
  have hInt80 : (-90595299621954643429803723371629 : Int) * 1099511627776 < ((-578721763217 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121463568289405250553732455727103 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.lo))) = N3.frac (-578721763217) 1099511627776 := root129_rdn_cert (-578721763217 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-578721763214 : Int)-1) * 172121720120779408653355581440000 < (-90595299621625928448018654948467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67840656286674112915300163780607 rfl
  have hInt84 : (-90595299621625928448018654948467 : Int) * 1099511627776 ≤ (-578721763214 : Int) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104281063834105295738055417659392 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.hi))) = N3.frac (-578721763214) 1099511627776 := root129_rup_cert (-578721763214 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P02.g.lo = N3.frac (-578721763217) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-578721763217 : Int) * 1099511627776 = (-578721763217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.lo))) = q11EdgeS001G016082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P02.g.hi = N3.frac (-289360881607) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-578721763214 : Int) * 549755813888 = (-289360881607 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P02AtanValue.hi))) = q11EdgeS001G016082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P02.l.lo = N3.frac (1416287720143) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416287720143 : Int) * 2199023255552 = (1416287720143 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.lo) = q11EdgeS001G016082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P02.l.hi = N3.frac (1416287720145) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416287720145 : Int) * 2199023255552 = (1416287720145 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P02LogValue.hi) = q11EdgeS001G016082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P02.a.lo = N3.frac (1669853298407) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669853298407 : Int) * 1099511627776 = (1669853298407 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P02AtanValue.lo = q11EdgeS001G016082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P02.a.hi = N3.frac (1669853298409) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669853298409 : Int) * 1099511627776 = (1669853298409 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P02AtanValue.hi = q11EdgeS001G016082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P02_exact : edge (q11EdgeS001G016082X - pinnedEdge 2) q11EdgeS001G016082Y = q11EdgeS001G016082P02 := by
  rw [q11EdgeS001G016082P02U_exact]
  exact q11EdgeS001G016082P02AtU_exact

end Li2Lean.P0.Q11Data
end
