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
def q11EdgeS001G016082F02U : Rat := ((383657676819871746581 : Rat) / 78271896254945845000)
def q11EdgeS001G016082F02LogArgument : Rat := ((147253395689896272132696054853779485189561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082F02AtanArgument : Rat := ((383657676819871746581 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082F02U_exact : q11EdgeS001G016082X + frequencyEdge 2 = q11EdgeS001G016082F02U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 2 + (5 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (383657676819871746581 : Int) * 78271896254945845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G016082X + frequencyEdge 2) = N3.frac (383657676819871746581) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082F02U = N3.frac (383657676819871746581) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (383657676819871746581 : Int) * 78271896254945845000 = (383657676819871746581 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X + frequencyEdge 2) = q11EdgeS001G016082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082F02LogArgument_exact : q11EdgeS001G016082F02U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082F02LogArgument := by
  have hBridge1 : q11EdgeS001G016082F02U = N3.frac (383657676819871746581) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (383657676819871746581 : Int) * (383657676819871746581 : Int) * (6126489743345005395941623882764025000000 : Int) = (147193212982821154494844492353779485189561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082F02U * q11EdgeS001G016082F02U) = N3.frac (147193212982821154494844492353779485189561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02U ^ 2) = (q11EdgeS001G016082F02U * q11EdgeS001G016082F02U) := pow_two q11EdgeS001G016082F02U
  have hBridge8 : (q11EdgeS001G016082F02U ^ 2) = N3.frac (147193212982821154494844492353779485189561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147193212982821154494844492353779485189561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (147253395689896272132696054853779485189561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082F02U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (147253395689896272132696054853779485189561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082F02LogArgument = N3.frac (147253395689896272132696054853779485189561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147253395689896272132696054853779485189561 : Int) * 6126489743345005395941623882764025000000 = (147253395689896272132696054853779485189561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082F02U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082F02AtanArgument_exact : q11EdgeS001G016082F02U / q11EdgeS001G016082Y = q11EdgeS001G016082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G016082F02U = N3.frac (383657676819871746581) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (383657676819871746581 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (383657676819871746581 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082F02U / q11EdgeS001G016082Y) = N3.frac (383657676819871746581) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082F02AtanArgument = N3.frac (383657676819871746581) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (383657676819871746581 : Int) * 7757751418750000000 = (383657676819871746581 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082F02U / q11EdgeS001G016082Y) = q11EdgeS001G016082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082F02LogK : Int := 5
def q11EdgeS001G016082F02LogDown : Rat := ((825854341011 : Rat) / 1099511627776)
def q11EdgeS001G016082F02LogUp : Rat := ((206463585253 : Rat) / 274877906944)
def q11EdgeS001G016082F02LogY : Rat := ((-273657286765 : Rat) / 1925365968787)
theorem q11EdgeS001G016082F02LogK_exact : logRed q11EdgeS001G016082F02LogArgument = q11EdgeS001G016082F02LogK := by
  have hBridge1 : q11EdgeS001G016082F02LogArgument = N3.frac (147253395689896272132696054853779485189561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2442473790544104891435918405294515348041 : Int) * 147253395689896272132696054853779485189561 + (-58706139177312904967866188078412764871951 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082F02LogArgument.num = (147253395689896272132696054853779485189561 : Int) ∧ q11EdgeS001G016082F02LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (2442473790544104891435918405294515348041) (-58706139177312904967866188078412764871951) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147253395689896272132696054853779485189561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147253395689896272132696054853779485189561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147253395689896272132696054853779485189561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98023835893520086335065982124224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147253395689896272132696054853779485189561 : Int) * 1 * (98023835893520086335065982124224400000000 : Int) = (147253395689896272132696054853779485189561 : Int) * 6126489743345005395941623882764025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082F02LogArgument / pow2z (4 : Int)) = N3.frac (147253395689896272132696054853779485189561) (98023835893520086335065982124224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98023835893520086335065982124224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98023835893520086335065982124224399999999 rfl
  have hInt41 : (4 : Int) * 98023835893520086335065982124224400000000 < (147253395689896272132696054853779485189561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49664843495608471057824236064440855568682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G016082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147253395689896272132696054853779485189561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G016082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G016082F02LogDown_exact : rdn (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK) = q11EdgeS001G016082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogArgument = N3.frac (147253395689896272132696054853779485189561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196047671787040172670131964248448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147253395689896272132696054853779485189561 : Int) * 1 * (196047671787040172670131964248448800000000 : Int) = (147253395689896272132696054853779485189561 : Int) * 6126489743345005395941623882764025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK) = N3.frac (147253395689896272132696054853779485189561) (196047671787040172670131964248448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196047671787040172670131964248448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825854341011 : Int) * 196047671787040172670131964248448800000000 ≤ (147253395689896272132696054853779485189561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114394158539420726922771823555762232846336 rfl
  have hInt18 : (147253395689896272132696054853779485189561 : Int) * 1099511627776 < ((825854341011 : Int)+1) * 196047671787040172670131964248448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81653513247619445747360140692686567153663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK)) = N3.frac (825854341011) 1099511627776 := root129_rdn_cert (825854341011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F02LogDown = N3.frac (825854341011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825854341011 : Int) * 1099511627776 = (825854341011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK)) = q11EdgeS001G016082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F02LogUp_exact : rup (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK) = q11EdgeS001G016082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogArgument = N3.frac (147253395689896272132696054853779485189561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196047671787040172670131964248448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147253395689896272132696054853779485189561 : Int) * 1 * (196047671787040172670131964248448800000000 : Int) = (147253395689896272132696054853779485189561 : Int) * 6126489743345005395941623882764025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK) = N3.frac (147253395689896272132696054853779485189561) (196047671787040172670131964248448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196047671787040172670131964248448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825854341012 : Int)-1) * 196047671787040172670131964248448800000000 < (147253395689896272132696054853779485189561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114394158539420726922771823555762232846335 rfl
  have hInt18 : (147253395689896272132696054853779485189561 : Int) * 1099511627776 ≤ (825854341012 : Int) * 196047671787040172670131964248448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81653513247619445747360140692686567153664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK)) = N3.frac (825854341012) 1099511627776 := root129_rup_cert (825854341012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F02LogUp = N3.frac (206463585253) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825854341012 : Int) * 274877906944 = (206463585253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082F02LogArgument / pow2z q11EdgeS001G016082F02LogK)) = q11EdgeS001G016082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F02LogY_exact : logCoordinate q11EdgeS001G016082F02LogDown = q11EdgeS001G016082F02LogY := by
  have hBridge1 : q11EdgeS001G016082F02LogDown = N3.frac (825854341011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825854341011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273657286765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082F02LogDown - (1 : Rat)) = N3.frac (-273657286765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825854341011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925365968787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082F02LogDown + (1 : Rat)) = N3.frac (1925365968787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273657286765 : Int) * 1099511627776 * (1925365968787 : Int) = (-273657286765 : Int) * 1099511627776 * (1925365968787 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082F02LogDown - (1 : Rat)) / (q11EdgeS001G016082F02LogDown + (1 : Rat))) = N3.frac (-273657286765) (1925365968787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082F02LogDown = ((q11EdgeS001G016082F02LogDown - (1 : Rat)) / (q11EdgeS001G016082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082F02LogDown = N3.frac (-273657286765) (1925365968787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt23 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273657286765 : Int) * 1925365968787 = (-273657286765 : Int) * 1925365968787 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082F02LogDown = q11EdgeS001G016082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082F02LogH0 : Rat := ((488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332 : Rat) / 485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357)
def q11EdgeS001G016082F02LogH1 : Rat := ((44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791 : Rat) / 130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253)
def q11EdgeS001G016082F02LogH2 : Rat := ((35820663581077956667757410554227692224101017466218270400382131067096238345312 : Rat) / 176515556729194830144704406077827592139163748639323379661457928147247150757185)
def q11EdgeS001G016082F02LogH3 : Rat := ((1382197651663631662365501188784785760074104523094239 : Rat) / 9523276630978152670500569212879892484580541329293573)
def q11EdgeS001G016082F02LogH4 : Rat := ((41451370046790366638252084 : Rat) / 366996377262547202766885531)
def q11EdgeS001G016082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F02LogP1 : Rat := ((74888310599581444165225 : Rat) / 3707034113763103058251369)
def q11EdgeS001G016082F02LogP2 : Rat := ((5608259064459382481284030226756824197099300625 : Rat) / 13742101920603394906927228301413986269235990374161)
def q11EdgeS001G016082F02LogP3 : Rat := ((419993046742152286788237885072618633056531509155029308093334445765625 : Rat) / 50942440614486242466004157598218641310003967861276588646885404948700476409)
def q11EdgeS001G016082F02LogP4 : Rat := ((31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625 : Rat) / 188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921)
def q11EdgeS001G016082F02LogP5 : Rat := ((2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625 : Rat) / 700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849)
def q11EdgeS001G016082F02LogP6 : Rat := ((176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625 : Rat) / 2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281)
theorem q11EdgeS001G016082F02LogH6_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 6 0 = q11EdgeS001G016082F02LogH6 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082F02LogH5_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 5 1 = q11EdgeS001G016082F02LogH5 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74888310599581444165225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3707034113763103058251369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH6)) = q11EdgeS001G016082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 5 0 q11EdgeS001G016082F02LogH6 q11EdgeS001G016082F02LogH5 q11EdgeS001G016082F02LogH6_exact hBridge32
theorem q11EdgeS001G016082F02LogH4_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 4 2 = q11EdgeS001G016082F02LogH4 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH4 = N3.frac (41451370046790366638252084) (366996377262547202766885531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40777375251394133640765059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74888310599581444165225 : Int) * (1 : Int) * (40777375251394133640765059 : Int) = (74888310599581444165225 : Int) * 3707034113763103058251369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH5) = N3.frac (74888310599581444165225) (40777375251394133640765059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40777375251394133640765059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366996377262547202766885531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40777375251394133640765059 + (74888310599581444165225 : Int) * 9) * (366996377262547202766885531 : Int) = (41451370046790366638252084 : Int) * 9 * 40777375251394133640765059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH5)) = N3.frac (41451370046790366638252084) (366996377262547202766885531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366996377262547202766885531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366996377262547202766885531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41451370046790366638252084 : Int) * 366996377262547202766885531 = (41451370046790366638252084 : Int) * 366996377262547202766885531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH5)) = q11EdgeS001G016082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 4 1 q11EdgeS001G016082F02LogH5 q11EdgeS001G016082F02LogH4 q11EdgeS001G016082F02LogH5_exact hBridge32
theorem q11EdgeS001G016082F02LogH3_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 3 3 = q11EdgeS001G016082F02LogH3 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH3 = N3.frac (1382197651663631662365501188784785760074104523094239) (9523276630978152670500569212879892484580541329293573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F02LogH4 = N3.frac (41451370046790366638252084) (366996377262547202766885531) := rfl
  have hInt19 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366996377262547202766885531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1360468090139736095785795601839984640654363047041939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74888310599581444165225 : Int) * (41451370046790366638252084 : Int) * (1360468090139736095785795601839984640654363047041939 : Int) = (3104223074842223797100798134971588488534496578900 : Int) * 3707034113763103058251369 * 366996377262547202766885531 := rfl
  have hBridge23 : ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH4) = N3.frac (3104223074842223797100798134971588488534496578900) (1360468090139736095785795601839984640654363047041939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1360468090139736095785795601839984640654363047041939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9523276630978152670500569212879892484580541329293573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1360468090139736095785795601839984640654363047041939 + (3104223074842223797100798134971588488534496578900 : Int) * 7) * (9523276630978152670500569212879892484580541329293573 : Int) = (1382197651663631662365501188784785760074104523094239 : Int) * 7 * 1360468090139736095785795601839984640654363047041939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH4)) = N3.frac (1382197651663631662365501188784785760074104523094239) (9523276630978152670500569212879892484580541329293573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9523276630978152670500569212879892484580541329293573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9523276630978152670500569212879892484580541329293573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1382197651663631662365501188784785760074104523094239 : Int) * 9523276630978152670500569212879892484580541329293573 = (1382197651663631662365501188784785760074104523094239 : Int) * 9523276630978152670500569212879892484580541329293573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH4)) = q11EdgeS001G016082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 3 2 q11EdgeS001G016082F02LogH4 q11EdgeS001G016082F02LogH3 q11EdgeS001G016082F02LogH4_exact hBridge32
theorem q11EdgeS001G016082F02LogH2_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 2 4 = q11EdgeS001G016082F02LogH2 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH2 = N3.frac (35820663581077956667757410554227692224101017466218270400382131067096238345312) (176515556729194830144704406077827592139163748639323379661457928147247150757185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F02LogH3 = N3.frac (1382197651663631662365501188784785760074104523094239) (9523276630978152670500569212879892484580541329293573) := rfl
  have hInt19 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9523276630978152670500569212879892484580541329293573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35303111345838966028940881215565518427832749727864675932291585629449430151437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74888310599581444165225 : Int) * (1382197651663631662365501188784785760074104523094239 : Int) * (35303111345838966028940881215565518427832749727864675932291585629449430151437 : Int) = (103510447047798127763305867732434759253653547670718893618109087529361638775 : Int) * 3707034113763103058251369 * 9523276630978152670500569212879892484580541329293573 := rfl
  have hBridge23 : ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH3) = N3.frac (103510447047798127763305867732434759253653547670718893618109087529361638775) (35303111345838966028940881215565518427832749727864675932291585629449430151437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35303111345838966028940881215565518427832749727864675932291585629449430151437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176515556729194830144704406077827592139163748639323379661457928147247150757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35303111345838966028940881215565518427832749727864675932291585629449430151437 + (103510447047798127763305867732434759253653547670718893618109087529361638775 : Int) * 5) * (176515556729194830144704406077827592139163748639323379661457928147247150757185 : Int) = (35820663581077956667757410554227692224101017466218270400382131067096238345312 : Int) * 5 * 35303111345838966028940881215565518427832749727864675932291585629449430151437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH3)) = N3.frac (35820663581077956667757410554227692224101017466218270400382131067096238345312) (176515556729194830144704406077827592139163748639323379661457928147247150757185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176515556729194830144704406077827592139163748639323379661457928147247150757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176515556729194830144704406077827592139163748639323379661457928147247150757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35820663581077956667757410554227692224101017466218270400382131067096238345312 : Int) * 176515556729194830144704406077827592139163748639323379661457928147247150757185 = (35820663581077956667757410554227692224101017466218270400382131067096238345312 : Int) * 176515556729194830144704406077827592139163748639323379661457928147247150757185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH3)) = q11EdgeS001G016082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 2 3 q11EdgeS001G016082F02LogH3 q11EdgeS001G016082F02LogH2 q11EdgeS001G016082F02LogH3_exact hBridge32
theorem q11EdgeS001G016082F02LogH1_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 1 5 = q11EdgeS001G016082F02LogH1 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH1 = N3.frac (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791) (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F02LogH2 = N3.frac (35820663581077956667757410554227692224101017466218270400382131067096238345312) (176515556729194830144704406077827592139163748639323379661457928147247150757185) := rfl
  have hInt19 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176515556729194830144704406077827592139163748639323379661457928147247150757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74888310599581444165225 : Int) * (35820663581077956667757410554227692224101017466218270400382131067096238345312 : Int) * (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) = (536509796028576270800197088397859415619592926932379692679820709302564784189514636466263114226435040 : Int) * 3707034113763103058251369 * 176515556729194830144704406077827592139163748639323379661457928147247150757185 := rfl
  have hBridge23 : ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH2) = N3.frac (536509796028576270800197088397859415619592926932379692679820709302564784189514636466263114226435040) (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 + (536509796028576270800197088397859415619592926932379692679820709302564784189514636466263114226435040 : Int) * 3) * (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) = (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791 : Int) * 3 * 130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH2)) = N3.frac (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791) (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791 : Int) * 130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 = (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791 : Int) * 130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH2)) = q11EdgeS001G016082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 1 4 q11EdgeS001G016082F02LogH2 q11EdgeS001G016082F02LogH1 q11EdgeS001G016082F02LogH2_exact hBridge32
theorem q11EdgeS001G016082F02LogH0_exact : hsum (q11EdgeS001G016082F02LogY ^ 2) 0 6 = q11EdgeS001G016082F02LogH0 := by
  have hBridge1 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt2 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge6 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge8 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F02LogH0 = N3.frac (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332) (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F02LogH1 = N3.frac (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791) (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253) := rfl
  have hInt19 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74888310599581444165225 : Int) * (44159789156362676240043633846570319884635518454164323946100846933197211666094059157595946981587290791 : Int) * (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) = (3307052006353716727097798436098326338814865189277437353991420217872046476209936533420215259363865708897892774548442324942975 : Int) * 3707034113763103058251369 * 130869838081002299907730310274517381407047776581695832760263078671683940645713633563389051602082567253 := rfl
  have hBridge23 : ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH1) = N3.frac (3307052006353716727097798436098326338814865189277437353991420217872046476209936533420215259363865708897892774548442324942975) (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 + (3307052006353716727097798436098326338814865189277437353991420217872046476209936533420215259363865708897892774548442324942975 : Int) * 1) * (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) = (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332 : Int) * 1 * 485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH1)) = N3.frac (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332) (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332 : Int) * 485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 = (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332 : Int) * 485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F02LogY ^ 2) * q11EdgeS001G016082F02LogH1)) = q11EdgeS001G016082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 0 5 q11EdgeS001G016082F02LogH1 q11EdgeS001G016082F02LogH0 q11EdgeS001G016082F02LogH1_exact hBridge32
theorem q11EdgeS001G016082F02LogP0_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F02LogP0 := by
  have hBridge1 : q11EdgeS001G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082F02LogP1_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F02LogP1 := by
  have hBridge1 : q11EdgeS001G016082F02LogP1 = N3.frac (74888310599581444165225) (3707034113763103058251369) := rfl
  have hBridge2 : q11EdgeS001G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt4 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge8 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge10 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74888310599581444165225 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1 * 3707034113763103058251369 := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogP0 * (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74888310599581444165225 : Int) * 3707034113763103058251369 = (74888310599581444165225 : Int) * 3707034113763103058251369 := rfl
  have hBridge19 : (q11EdgeS001G016082F02LogP0 * (q11EdgeS001G016082F02LogY ^ 2)) = q11EdgeS001G016082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 0 q11EdgeS001G016082F02LogP0 q11EdgeS001G016082F02LogP1 q11EdgeS001G016082F02LogP0_exact hBridge19
theorem q11EdgeS001G016082F02LogP2_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F02LogP2 := by
  have hBridge1 : q11EdgeS001G016082F02LogP2 = N3.frac (5608259064459382481284030226756824197099300625) (13742101920603394906927228301413986269235990374161) := rfl
  have hBridge2 : q11EdgeS001G016082F02LogP1 = N3.frac (74888310599581444165225) (3707034113763103058251369) := rfl
  have hBridge3 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt4 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge8 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge10 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge9.trans hBridge8
  have hInt11 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13742101920603394906927228301413986269235990374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74888310599581444165225 : Int) * (74888310599581444165225 : Int) * (13742101920603394906927228301413986269235990374161 : Int) = (5608259064459382481284030226756824197099300625 : Int) * 3707034113763103058251369 * 3707034113763103058251369 := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogP1 * (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (5608259064459382481284030226756824197099300625) (13742101920603394906927228301413986269235990374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13742101920603394906927228301413986269235990374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13742101920603394906927228301413986269235990374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5608259064459382481284030226756824197099300625 : Int) * 13742101920603394906927228301413986269235990374161 = (5608259064459382481284030226756824197099300625 : Int) * 13742101920603394906927228301413986269235990374161 := rfl
  have hBridge19 : (q11EdgeS001G016082F02LogP1 * (q11EdgeS001G016082F02LogY ^ 2)) = q11EdgeS001G016082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 1 q11EdgeS001G016082F02LogP1 q11EdgeS001G016082F02LogP2 q11EdgeS001G016082F02LogP1_exact hBridge19
theorem q11EdgeS001G016082F02LogP3_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F02LogP3 := by
  have hBridge1 : q11EdgeS001G016082F02LogP3 = N3.frac (419993046742152286788237885072618633056531509155029308093334445765625) (50942440614486242466004157598218641310003967861276588646885404948700476409) := rfl
  have hBridge2 : q11EdgeS001G016082F02LogP2 = N3.frac (5608259064459382481284030226756824197099300625) (13742101920603394906927228301413986269235990374161) := rfl
  have hBridge3 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt4 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge8 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge10 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge9.trans hBridge8
  have hInt11 : (13742101920603394906927228301413986269235990374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50942440614486242466004157598218641310003967861276588646885404948700476409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5608259064459382481284030226756824197099300625 : Int) * (74888310599581444165225 : Int) * (50942440614486242466004157598218641310003967861276588646885404948700476409 : Int) = (419993046742152286788237885072618633056531509155029308093334445765625 : Int) * 13742101920603394906927228301413986269235990374161 * 3707034113763103058251369 := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogP2 * (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (419993046742152286788237885072618633056531509155029308093334445765625) (50942440614486242466004157598218641310003967861276588646885404948700476409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50942440614486242466004157598218641310003967861276588646885404948700476409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50942440614486242466004157598218641310003967861276588646885404948700476409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419993046742152286788237885072618633056531509155029308093334445765625 : Int) * 50942440614486242466004157598218641310003967861276588646885404948700476409 = (419993046742152286788237885072618633056531509155029308093334445765625 : Int) * 50942440614486242466004157598218641310003967861276588646885404948700476409 := rfl
  have hBridge19 : (q11EdgeS001G016082F02LogP2 * (q11EdgeS001G016082F02LogY ^ 2)) = q11EdgeS001G016082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 2 q11EdgeS001G016082F02LogP2 q11EdgeS001G016082F02LogP3 q11EdgeS001G016082F02LogP2_exact hBridge19
theorem q11EdgeS001G016082F02LogP4_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F02LogP4 := by
  have hBridge1 : q11EdgeS001G016082F02LogP4 = N3.frac (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625) (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921) := rfl
  have hBridge2 : q11EdgeS001G016082F02LogP3 = N3.frac (419993046742152286788237885072618633056531509155029308093334445765625) (50942440614486242466004157598218641310003967861276588646885404948700476409) := rfl
  have hBridge3 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt4 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge8 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge10 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge9.trans hBridge8
  have hInt11 : (50942440614486242466004157598218641310003967861276588646885404948700476409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (419993046742152286788237885072618633056531509155029308093334445765625 : Int) * (74888310599581444165225 : Int) * (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 : Int) = (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625 : Int) * 50942440614486242466004157598218641310003967861276588646885404948700476409 * 3707034113763103058251369 := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogP3 * (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625) (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625 : Int) * 188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 = (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625 : Int) * 188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 := rfl
  have hBridge19 : (q11EdgeS001G016082F02LogP3 * (q11EdgeS001G016082F02LogY ^ 2)) = q11EdgeS001G016082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 3 q11EdgeS001G016082F02LogP3 q11EdgeS001G016082F02LogP4 q11EdgeS001G016082F02LogP3_exact hBridge19
theorem q11EdgeS001G016082F02LogP5_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F02LogP5 := by
  have hBridge1 : q11EdgeS001G016082F02LogP5 = N3.frac (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625) (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849) := rfl
  have hBridge2 : q11EdgeS001G016082F02LogP4 = N3.frac (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625) (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921) := rfl
  have hBridge3 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt4 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge8 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge10 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge9.trans hBridge8
  have hInt11 : (188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31452569734090828025218978019428541636047108612834382421016249917236383540564306864125390625 : Int) * (74888310599581444165225 : Int) * (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 : Int) = (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625 : Int) * 188845365196251515018369856095984677355047296654683741356800979324219250571015344247314648776453921 * 3707034113763103058251369 := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogP4 * (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625) (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625 : Int) * 700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 = (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625 : Int) * 700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 := rfl
  have hBridge19 : (q11EdgeS001G016082F02LogP4 * (q11EdgeS001G016082F02LogY ^ 2)) = q11EdgeS001G016082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 4 q11EdgeS001G016082F02LogP4 q11EdgeS001G016082F02LogP5 q11EdgeS001G016082F02LogP4_exact hBridge19
theorem q11EdgeS001G016082F02LogP6_exact : (q11EdgeS001G016082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F02LogP6 := by
  have hBridge1 : q11EdgeS001G016082F02LogP6 = N3.frac (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625) (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281) := rfl
  have hBridge2 : q11EdgeS001G016082F02LogP5 = N3.frac (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625) (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849) := rfl
  have hBridge3 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hInt4 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge8 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge10 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge9.trans hBridge8
  have hInt11 : (700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2355429811401588681182912172633770966448233736616939835327574904236172542218558612540511286937244859626680166015625 : Int) * (74888310599581444165225 : Int) * (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 : Int) = (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625 : Int) * 700056211008555781618885050050383711720977402595114926610013351871735542758872799116193435815762469157218254459478863667849 * 3707034113763103058251369 := rfl
  have hBridge15 : (q11EdgeS001G016082F02LogP5 * (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625) (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625 : Int) * 2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 = (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625 : Int) * 2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 := rfl
  have hBridge19 : (q11EdgeS001G016082F02LogP5 * (q11EdgeS001G016082F02LogY ^ 2)) = q11EdgeS001G016082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02LogY ^ 2) 5 q11EdgeS001G016082F02LogP5 q11EdgeS001G016082F02LogP6 q11EdgeS001G016082F02LogP5_exact hBridge19
def q11EdgeS001G016082F02LogPositive : QI := ⟨((3495933430399 : Rat) / 1099511627776), ((3495933430445 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F02LogPositive_exact : logPos q11EdgeS001G016082F02LogArgument q11EdgeS001G016082F02LogK = q11EdgeS001G016082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082F02LogArgument q11EdgeS001G016082F02LogK q11EdgeS001G016082F02LogDown q11EdgeS001G016082F02LogUp q11EdgeS001G016082F02LogY q11EdgeS001G016082F02LogH0 q11EdgeS001G016082F02LogP6 q11EdgeS001G016082F02LogPositive
    q11EdgeS001G016082F02LogDown_exact q11EdgeS001G016082F02LogUp_exact q11EdgeS001G016082F02LogY_exact q11EdgeS001G016082F02LogH0_exact q11EdgeS001G016082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02LogDown = N3.frac (825854341011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082F02LogUp = N3.frac (206463585253) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G016082F02LogY = N3.frac (-273657286765) (1925365968787) := rfl
  have hBridge7 : q11EdgeS001G016082F02LogH0 = N3.frac (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332) (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357) := rfl
  have hBridge8 : q11EdgeS001G016082F02LogP6 = N3.frac (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625) (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825854341011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825854341010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925365968787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925365968786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273657286765 : Int) * 1 < (0 : Int) * 1925365968787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273657286764 rfl
  have hBridge16 : q11EdgeS001G016082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082F02LogY) = N3.frac (273657286765) (1925365968787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273657286765) (1925365968787))
  have hInt18 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273657286765 : Int) * (488446006235282873388985138121014238561452205187692081494730673064984777608108786320942266279687256834850143114967294846762332 : Int) * (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) = (-133666808797547783343902693335105526754659447189889872594123261635386000766261976927546207088309365338170791860213895369476746219924135980 : Int) * 1925365968787 * 485138954228929156661887339684915912222637339998414644140739252847112731131898849787522051020323391125952250340418852521819357 := rfl
  have hBridge22 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0) = N3.frac (-133666808797547783343902693335105526754659447189889872594123261635386000766261976927546207088309365338170791860213895369476746219924135980) (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-133666808797547783343902693335105526754659447189889872594123261635386000766261976927546207088309365338170791860213895369476746219924135980 : Int) * (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) = (-267333617595095566687805386670211053509318894379779745188246523270772001532523953855092414176618730676341583720427790738953492439848271960 : Int) * 1 * 934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) = N3.frac (-267333617595095566687805386670211053509318894379779745188246523270772001532523953855092414176618730676341583720427790738953492439848271960) (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4996579329742625825195779113615793350652502212122912174595073131023252624116028470738416319078412484007810632598946976901672743754344086488476296359966793274147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273657286765 : Int) * (176394159311755715598905189433504955045755269971950084621070261436022260947236118578079641608392956270766896244178066641376394492431640625 : Int) * (4996579329742625825195779113615793350652502212122912174595073131023252624116028470738416319078412484007810632598946976901672743754344086488476296359966793274147 : Int) = (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * 1925365968787 * 2595132255760457452893079856384445818602909549756008961999630647844474263742895462444757198562049461102491922050678852680223797689462410663565535281 := rfl
  have hBridge32 : ((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) = N3.frac (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125) (4996579329742625825195779113615793350652502212122912174595073131023252624116028470738416319078412484007810632598946976901672743754344086488476296359966793274147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925365968787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273657286765 : Int) * (-273657286765 : Int) * (3707034113763103058251369 : Int) = (74888310599581444165225 : Int) * 1925365968787 * 1925365968787 := rfl
  have hBridge37 : (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) = N3.frac (74888310599581444165225) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082F02LogY ^ 2) = (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogY) := pow_two q11EdgeS001G016082F02LogY
  have hBridge39 : (q11EdgeS001G016082F02LogY ^ 2) = N3.frac (74888310599581444165225) (3707034113763103058251369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3707034113763103058251369 - (74888310599581444165225 : Int) * 1) * (3707034113763103058251369 : Int) = (3632145803163521614086144 : Int) * 1 * 3707034113763103058251369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2)) = N3.frac (3632145803163521614086144) (3707034113763103058251369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4996579329742625825195779113615793350652502212122912174595073131023252624116028470738416319078412484007810632598946976901672743754344086488476296359966793274147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3707034113763103058251369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4895640041541317828788806632718799072976372785978516338906275670869271928350115126004731954405030081413018454570486992013384940583431016759016152304393987817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3632145803163521614086144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * 3707034113763103058251369 * (4895640041541317828788806632718799072976372785978516338906275670869271928350115126004731954405030081413018454570486992013384940583431016759016152304393987817472 : Int) = (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * 4996579329742625825195779113615793350652502212122912174595073131023252624116028470738416319078412484007810632598946976901672743754344086488476296359966793274147 * (3632145803163521614086144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))) = N3.frac (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125) (4895640041541317828788806632718799072976372785978516338906275670869271928350115126004731954405030081413018454570486992013384940583431016759016152304393987817472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4895640041541317828788806632718799072976372785978516338906275670869271928350115126004731954405030081413018454570486992013384940583431016759016152304393987817472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * (2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 : Int) = (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * 1 * 4895640041541317828788806632718799072976372785978516338906275670869271928350115126004731954405030081413018454570486992013384940583431016759016152304393987817472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2)))) = N3.frac (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125) (2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G016082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G016082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G016082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206463585253 : Int) * 1099511627776 - (825854341011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G016082F02LogUp - q11EdgeS001G016082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825854341011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825854341011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825854341011 : Int) = (1 : Int) * 1099511627776 * (825854341011 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082F02LogUp - q11EdgeS001G016082F02LogDown) / q11EdgeS001G016082F02LogDown) = N3.frac (1) (825854341011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-267333617595095566687805386670211053509318894379779745188246523270772001532523953855092414176618730676341583720427790738953492439848271960 : Int) * 2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 - (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * 934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959) * (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) = (-23118920887129821542213004867441527543757292104223300754227293142185977321461268754667198398489211897080708704434900663649876862835870118892641094530572634654845 : Int) * 934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 * 2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) = N3.frac (-23118920887129821542213004867441527543757292104223300754227293142185977321461268754667198398489211897080708704434900663649876862835870118892641094530572634654845) (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23118920887129821542213004867441527543757292104223300754227293142185977321461268754667198398489211897080708704434900663649876862835870118892641094530572634654845 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288) * (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 : Int) = (24493837756052595345287307890840099314783162693885793328161569588996455973805844543231370351427840754488997452074390379625897726545007617484211216967964971172407650947793314323 : Int) * 80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogK : Rat) * L2.lo)) = N3.frac (24493837756052595345287307890840099314783162693885793328161569588996455973805844543231370351427840754488997452074390379625897726545007617484211216967964971172407650947793314323) (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-267333617595095566687805386670211053509318894379779745188246523270772001532523953855092414176618730676341583720427790738953492439848271960 : Int) * 2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 + (48271547038448228899277381144851313382004683610723937813414240895011064564961455035887084526636417064995361511962038644602420401917132100675048828125 : Int) * 934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959) * (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) = (-23118920883943899437675421760089220388197105421010991635919513246500637422390538493379742366120664318322705178145206803860382312292110372366110375886019411998595 : Int) * 934070032605294236297905612772298276667169996558208316360162284732339751571569884000043382866870187781256173214583294529031604346114409959 * 2447820020770658914394403316359399536488186392989258169453137835434635964175057563002365977202515040706509227285243496006692470291715508379508076152196993908736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) = N3.frac (-23118920883943899437675421760089220388197105421010991635919513246500637422390538493379742366120664318322705178145206803860382312292110372366110375886019411998595) (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825854341011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23118920883943899437675421760089220388197105421010991635919513246500637422390538493379742366120664318322705178145206803860382312292110372366110375886019411998595 : Int) * 825854341011 + (1 : Int) * 80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288) * (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) = (-23118920883846087927008123811530426008734355286323475475624749061409660050470007248358834913042509347089317556271887207590552303843619670024820371029376566720387 : Int) * 80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 * 825854341011 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogUp - q11EdgeS001G016082F02LogDown) / q11EdgeS001G016082F02LogDown)) = N3.frac (-23118920883846087927008123811530426008734355286323475475624749061409660050470007248358834913042509347089317556271887207590552303843619670024820371029376566720387) (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23118920883846087927008123811530426008734355286323475475624749061409660050470007248358834913042509347089317556271887207590552303843619670024820371029376566720387 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288) * (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 : Int) = (24493837756365756586399899763945936207473631802953626866419463612473966890415706799200902213642462016837819238420962152942843620928849668581024893906911611837183197266335079917 : Int) * 80778060685431744175015309439860184704110150968645519591953548569342986817776899579078077247682996343314804500413035368220851519626611776523766513022500798988288 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogUp - q11EdgeS001G016082F02LogDown) / q11EdgeS001G016082F02LogDown)) + ((q11EdgeS001G016082F02LogK : Rat) * L2.hi)) = N3.frac (24493837756365756586399899763945936207473631802953626866419463612473966890415706799200902213642462016837819238420962152942843620928849668581024893906911611837183197266335079917) (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495933430399 : Int) * 7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 ≤ (24493837756052595345287307890840099314783162693885793328161569588996455973805844543231370351427840754488997452074390379625897726545007617484211216967964971172407650947793314323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3962741540984928144858837402983521051277565828148421586848595941293479098530122280407045497171761684305182175089013016709951714756039586398531663526441779444656226491745435648 rfl
  have hInt115 : (24493837756052595345287307890840099314783162693885793328161569588996455973805844543231370351427840754488997452074390379625897726545007617484211216967964971172407650947793314323 : Int) * 1099511627776 < ((3495933430399 : Int)+1) * 7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3740854639495241549566298156085176373049345236824028630584718245693728964383476693732938371206209616136064286818663238346510718069679462723684228599880089355343773508254564351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogK : Rat) * L2.lo))) = N3.frac (3495933430399) 1099511627776 := root129_rdn_cert (3495933430399 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495933430445 : Int)-1) * 7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 < (24493837756365756586399899763945936207473631802953626866419463612473966890415706799200902213642462016837819238420962152942843620928849668581024893906911611837183197266335079917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625339391435595584675295853743663188784703556130790837809445577388560863621719328402543852656036586100313946173644638067492391934854474019830365976273361824197125391716974591 rfl
  have hInt119 : (24493837756365756586399899763945936207473631802953626866419463612473966890415706799200902213642462016837819238420962152942843620928849668581024893906911611837183197266335079917 : Int) * 1099511627776 ≤ (3495933430445 : Int) * 7703596180480169694425135559068697424326911064972450217433314186987208062913598974139983868377971300441246461907676255056462432825719049122215892126321868800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6078256789044574109749839705325034235542207508841659379623868609598647199291879645737440015721934714340932515734031616988970040890864575102385526150048506975802874608283025408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogUp - q11EdgeS001G016082F02LogDown) / q11EdgeS001G016082F02LogDown)) + ((q11EdgeS001G016082F02LogK : Rat) * L2.hi))) = N3.frac (3495933430445) 1099511627776 := root129_rup_cert (3495933430445 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082F02LogPositive.lo = N3.frac (3495933430399) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G016082F02LogPositive.hi = N3.frac (3495933430445) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495933430399 : Int) * 1099511627776 = (3495933430399 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogK : Rat) * L2.lo))) = q11EdgeS001G016082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495933430445 : Int) * 1099511627776 = (3495933430445 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082F02LogY * q11EdgeS001G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F02LogY) * q11EdgeS001G016082F02LogP6) / ((1 : Rat) - (q11EdgeS001G016082F02LogY ^ 2))))) + ((q11EdgeS001G016082F02LogUp - q11EdgeS001G016082F02LogDown) / q11EdgeS001G016082F02LogDown)) + ((q11EdgeS001G016082F02LogK : Rat) * L2.hi))) = q11EdgeS001G016082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082F02LogValue : QI := ⟨((3495933430399 : Rat) / 1099511627776), ((3495933430445 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F02LogValue_exact : logI q11EdgeS001G016082F02LogArgument = q11EdgeS001G016082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082F02LogArgument q11EdgeS001G016082F02LogK q11EdgeS001G016082F02LogPositive q11EdgeS001G016082F02LogValue q11EdgeS001G016082F02LogK_exact q11EdgeS001G016082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02LogArgument = N3.frac (147253395689896272132696054853779485189561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (147253395689896272132696054853779485189561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147253395689896272132696054853779485189560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F02LogPositive.lo = N3.frac (3495933430399) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082F02LogPositive.hi = N3.frac (3495933430445) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082F02LogValue.lo = N3.frac (3495933430399) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082F02LogValue.hi = N3.frac (3495933430445) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495933430399 : Int) * 1099511627776 = (3495933430399 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082F02LogPositive.lo = q11EdgeS001G016082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3495933430445 : Int) * 1099511627776 = (3495933430445 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082F02LogPositive.hi = q11EdgeS001G016082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082F02AtanMagnitude : Rat := ((383657676819871746581 : Rat) / 7757751418750000000)
def q11EdgeS001G016082F02AtanReduced : Rat := ((7757751418750000000 : Rat) / 383657676819871746581)
def q11EdgeS001G016082F02AtanRatio : Rat := ((7757751418750000000 : Rat) / 383657676819871746581)
def q11EdgeS001G016082F02AtanDown : Rat := ((5558169695 : Rat) / 274877906944)
def q11EdgeS001G016082F02AtanUp : Rat := ((22232678781 : Rat) / 1099511627776)
def q11EdgeS001G016082F02AtanIndex : Nat := 0
theorem q11EdgeS001G016082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082F02AtanArgument = q11EdgeS001G016082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082F02AtanArgument = N3.frac (383657676819871746581) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (383657676819871746581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383657676819871746581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082F02AtanMagnitude = N3.frac (383657676819871746581) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383657676819871746581 : Int) * 7757751418750000000 = (383657676819871746581 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082F02AtanArgument = q11EdgeS001G016082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082F02AtanMagnitude = q11EdgeS001G016082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G016082F02AtanMagnitude = N3.frac (383657676819871746581) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (383657676819871746581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375899925401121746580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (383657676819871746581 : Int) = (7757751418750000000 : Int) * 1 * (383657676819871746581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082F02AtanMagnitude) = N3.frac (7757751418750000000) (383657676819871746581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082F02AtanReduced = N3.frac (7757751418750000000) (383657676819871746581) := rfl
  have hInt14 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 383657676819871746581 = (7757751418750000000 : Int) * 383657676819871746581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082F02AtanMagnitude) = q11EdgeS001G016082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082F02AtanIndex_exact : atIdx q11EdgeS001G016082F02AtanReduced = q11EdgeS001G016082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G016082F02AtanReduced = N3.frac (7757751418750000000) (383657676819871746581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (383657676819871746581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383657676819871746580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 383657676819871746581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321595665469871746580 rfl
  have hBridge13 : q11EdgeS001G016082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082F02AtanIndex]
theorem q11EdgeS001G016082F02AtanRatio_exact : (q11EdgeS001G016082F02AtanReduced - (q11EdgeS001G016082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082F02AtanReduced * ((q11EdgeS001G016082F02AtanIndex : Rat) / 4)) = q11EdgeS001G016082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G016082F02AtanReduced = N3.frac (7757751418750000000) (383657676819871746581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 383657676819871746581) * (383657676819871746581 : Int) = (7757751418750000000 : Int) * 383657676819871746581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082F02AtanReduced - ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (383657676819871746581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 383657676819871746581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082F02AtanReduced * ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082F02AtanReduced * ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (383657676819871746581 : Int) = (7757751418750000000 : Int) * 383657676819871746581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F02AtanReduced - ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F02AtanReduced * ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (383657676819871746581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082F02AtanRatio = N3.frac (7757751418750000000) (383657676819871746581) := rfl
  have hInt35 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (383657676819871746581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 383657676819871746581 = (7757751418750000000 : Int) * 383657676819871746581 := rfl
  have hBridge38 : ((q11EdgeS001G016082F02AtanReduced - ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F02AtanReduced * ((q11EdgeS001G016082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082F02AtanDown_exact : rdn q11EdgeS001G016082F02AtanRatio = q11EdgeS001G016082F02AtanDown := by
  have hBridge1 : q11EdgeS001G016082F02AtanRatio = N3.frac (7757751418750000000) (383657676819871746581) := rfl
  have hInt2 : 0 < (383657676819871746581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22232678780 : Int) * 383657676819871746581 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94125444667063748820 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((22232678780 : Int)+1) * 383657676819871746581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289532232152807997760 rfl
  have hBridge5 : (rdn q11EdgeS001G016082F02AtanRatio) = N3.frac (22232678780) 1099511627776 := root129_rdn_cert (22232678780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22232678780 : Int) * 274877906944 = (5558169695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082F02AtanRatio) = q11EdgeS001G016082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082F02AtanUp_exact : rup q11EdgeS001G016082F02AtanRatio = q11EdgeS001G016082F02AtanUp := by
  have hBridge1 : q11EdgeS001G016082F02AtanRatio = N3.frac (7757751418750000000) (383657676819871746581) := rfl
  have hInt2 : 0 < (383657676819871746581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22232678781 : Int)-1) * 383657676819871746581 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94125444667063748819 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (22232678781 : Int) * 383657676819871746581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289532232152807997761 rfl
  have hBridge5 : (rup q11EdgeS001G016082F02AtanRatio) = N3.frac (22232678781) 1099511627776 := root129_rup_cert (22232678781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F02AtanUp = N3.frac (22232678781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22232678781 : Int) * 1099511627776 = (22232678781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082F02AtanRatio) = q11EdgeS001G016082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082F02AtanH0 : Rat := ((1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS001G016082F02AtanH1 : Rat := ((7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS001G016082F02AtanH2 : Rat := ((298844613604973806366286057353287706923539353187036042596601039414112133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G016082F02AtanH3 : Rat := ((565010410882265281456837859281407893438084319679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G016082F02AtanH4 : Rat := ((830858461731831810073271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G016082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F02AtanP1 : Rat := ((30893250358416393025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G016082F02AtanP2 : Rat := ((954392917707794596101473289051268650625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G016082F02AtanP3 : Rat := ((29484299347046392499445229749259888391059715307271411890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G016082F02AtanP4 : Rat := ((910865841370797187921217030940896607309259910354056363205649785786908312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G016082F02AtanP5 : Rat := ((28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G016082F02AtanP6 : Rat := ((869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G016082F02AtanH6_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 6 0 = q11EdgeS001G016082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082F02AtanH5_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 5 1 = q11EdgeS001G016082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-30893250358416393025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH6)) = q11EdgeS001G016082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F02AtanDown ^ 2) 5 0 q11EdgeS001G016082F02AtanH6 q11EdgeS001G016082F02AtanH5 q11EdgeS001G016082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_206036ec467f37a0 : q11EdgeS001G016082F02AtanH4 = N3.frac (830858461731831810073271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanH4_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 4 2 = q11EdgeS001G016082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH4 = N3.frac (830858461731831810073271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_206036ec467f37a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-30893250358416393025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-30893250358416393025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH5) = N3.frac (-30893250358416393025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-30893250358416393025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830858461731831810073271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH5)) = N3.frac (830858461731831810073271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830858461731831810073271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830858461731831810073271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH5)) = q11EdgeS001G016082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F02AtanDown ^ 2) 4 1 q11EdgeS001G016082F02AtanH5 q11EdgeS001G016082F02AtanH4 q11EdgeS001G016082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ce2cbc20faf6eff : q11EdgeS001G016082F02AtanH3 = N3.frac (565010410882265281456837859281407893438084319679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanH3_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 3 3 = q11EdgeS001G016082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH3 = N3.frac (565010410882265281456837859281407893438084319679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ce2cbc20faf6eff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F02AtanH4 = N3.frac (830858461731831810073271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_206036ec467f37a0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-30893250358416393025 : Int) * (830858461731831810073271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-25667918470690206034769231513168652783334775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH4) = N3.frac (-25667918470690206034769231513168652783334775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-25667918470690206034769231513168652783334775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565010410882265281456837859281407893438084319679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH4)) = N3.frac (565010410882265281456837859281407893438084319679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565010410882265281456837859281407893438084319679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565010410882265281456837859281407893438084319679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH4)) = q11EdgeS001G016082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F02AtanDown ^ 2) 3 2 q11EdgeS001G016082F02AtanH4 q11EdgeS001G016082F02AtanH3 q11EdgeS001G016082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d5d62c90a66b228 : q11EdgeS001G016082F02AtanH2 = N3.frac (298844613604973806366286057353287706923539353187036042596601039414112133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanH2_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 2 4 = q11EdgeS001G016082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH2 = N3.frac (298844613604973806366286057353287706923539353187036042596601039414112133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3d5d62c90a66b228
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F02AtanH3 = N3.frac (565010410882265281456837859281407893438084319679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ce2cbc20faf6eff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30893250358416393025 : Int) * (565010410882265281456837859281407893438084319679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-17455008078497535396361186317191597149860834018765014775158205838975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH3) = N3.frac (-17455008078497535396361186317191597149860834018765014775158205838975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-17455008078497535396361186317191597149860834018765014775158205838975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298844613604973806366286057353287706923539353187036042596601039414112133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH3)) = N3.frac (298844613604973806366286057353287706923539353187036042596601039414112133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298844613604973806366286057353287706923539353187036042596601039414112133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298844613604973806366286057353287706923539353187036042596601039414112133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH3)) = q11EdgeS001G016082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F02AtanDown ^ 2) 2 3 q11EdgeS001G016082F02AtanH3 q11EdgeS001G016082F02AtanH2 q11EdgeS001G016082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7be60701419badbb : q11EdgeS001G016082F02AtanH1 = N3.frac (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanH1_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 1 5 = q11EdgeS001G016082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH1 = N3.frac (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7be60701419badbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F02AtanH2 = N3.frac (298844613604973806366286057353287706923539353187036042596601039414112133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3d5d62c90a66b228
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30893250358416393025 : Int) * (298844613604973806366286057353287706923539353187036042596601039414112133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-1846456293272533105353964123747697218765858032690739131777288327804803864914835998549814465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH2) = N3.frac (-1846456293272533105353964123747697218765858032690739131777288327804803864914835998549814465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-1846456293272533105353964123747697218765858032690739131777288327804803864914835998549814465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH2)) = N3.frac (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH2)) = q11EdgeS001G016082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F02AtanDown ^ 2) 1 4 q11EdgeS001G016082F02AtanH2 q11EdgeS001G016082F02AtanH1 q11EdgeS001G016082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_569843fee4d973b4 : q11EdgeS001G016082F02AtanH0 = N3.frac (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanH0_exact : hsum (-q11EdgeS001G016082F02AtanDown ^ 2) 0 6 = q11EdgeS001G016082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge8 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (-30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F02AtanH0 = N3.frac (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_569843fee4d973b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F02AtanH1 = N3.frac (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7be60701419badbb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30893250358416393025 : Int) * (7527038512238988041742821300237313986027461324956609643219397812485988480060377630055286887231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-232534685216041111037531824831126545417041524963563717549023104426211476275428560594648176012762848202914949963775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH1) = N3.frac (-232534685216041111037531824831126545417041524963563717549023104426211476275428560594648176012762848202914949963775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-232534685216041111037531824831126545417041524963563717549023104426211476275428560594648176012762848202914949963775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH1)) = N3.frac (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F02AtanDown ^ 2)) * q11EdgeS001G016082F02AtanH1)) = q11EdgeS001G016082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F02AtanDown ^ 2) 0 5 q11EdgeS001G016082F02AtanH1 q11EdgeS001G016082F02AtanH0 q11EdgeS001G016082F02AtanH1_exact hBridge33
theorem q11EdgeS001G016082F02AtanP0_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98099f36909a5e94 : q11EdgeS001G016082F02AtanP1 = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanP1_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP1 = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98099f36909a5e94
  have hBridge2 : q11EdgeS001G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge10 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (30893250358416393025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02AtanP0 * (q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30893250358416393025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (30893250358416393025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F02AtanP0 * (q11EdgeS001G016082F02AtanDown ^ 2)) = q11EdgeS001G016082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02AtanDown ^ 2) 0 q11EdgeS001G016082F02AtanP0 q11EdgeS001G016082F02AtanP1 q11EdgeS001G016082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5bb30f68528f48b4 : q11EdgeS001G016082F02AtanP2 = N3.frac (954392917707794596101473289051268650625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanP2_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP2 = N3.frac (954392917707794596101473289051268650625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5bb30f68528f48b4
  have hBridge2 : q11EdgeS001G016082F02AtanP1 = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98099f36909a5e94
  have hBridge3 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge10 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30893250358416393025 : Int) * (30893250358416393025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (954392917707794596101473289051268650625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02AtanP1 * (q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (954392917707794596101473289051268650625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (954392917707794596101473289051268650625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (954392917707794596101473289051268650625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F02AtanP1 * (q11EdgeS001G016082F02AtanDown ^ 2)) = q11EdgeS001G016082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02AtanDown ^ 2) 1 q11EdgeS001G016082F02AtanP1 q11EdgeS001G016082F02AtanP2 q11EdgeS001G016082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a86e39429b9aa114 : q11EdgeS001G016082F02AtanP3 = N3.frac (29484299347046392499445229749259888391059715307271411890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanP3_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP3 = N3.frac (29484299347046392499445229749259888391059715307271411890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a86e39429b9aa114
  have hBridge2 : q11EdgeS001G016082F02AtanP2 = N3.frac (954392917707794596101473289051268650625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5bb30f68528f48b4
  have hBridge3 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge10 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (954392917707794596101473289051268650625 : Int) * (30893250358416393025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (29484299347046392499445229749259888391059715307271411890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02AtanP2 * (q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (29484299347046392499445229749259888391059715307271411890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29484299347046392499445229749259888391059715307271411890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (29484299347046392499445229749259888391059715307271411890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F02AtanP2 * (q11EdgeS001G016082F02AtanDown ^ 2)) = q11EdgeS001G016082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02AtanDown ^ 2) 2 q11EdgeS001G016082F02AtanP2 q11EdgeS001G016082F02AtanP3 q11EdgeS001G016082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_051426645d9b8e6d : q11EdgeS001G016082F02AtanP4 = N3.frac (910865841370797187921217030940896607309259910354056363205649785786908312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanP4_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP4 = N3.frac (910865841370797187921217030940896607309259910354056363205649785786908312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_051426645d9b8e6d
  have hBridge2 : q11EdgeS001G016082F02AtanP3 = N3.frac (29484299347046392499445229749259888391059715307271411890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a86e39429b9aa114
  have hBridge3 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge10 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29484299347046392499445229749259888391059715307271411890625 : Int) * (30893250358416393025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (910865841370797187921217030940896607309259910354056363205649785786908312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02AtanP3 * (q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (910865841370797187921217030940896607309259910354056363205649785786908312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (910865841370797187921217030940896607309259910354056363205649785786908312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (910865841370797187921217030940896607309259910354056363205649785786908312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F02AtanP3 * (q11EdgeS001G016082F02AtanDown ^ 2)) = q11EdgeS001G016082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02AtanDown ^ 2) 3 q11EdgeS001G016082F02AtanP3 q11EdgeS001G016082F02AtanP4 q11EdgeS001G016082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b50314100bfc709f : q11EdgeS001G016082F02AtanP5 = N3.frac (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanP5_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP5 = N3.frac (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b50314100bfc709f
  have hBridge2 : q11EdgeS001G016082F02AtanP4 = N3.frac (910865841370797187921217030940896607309259910354056363205649785786908312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_051426645d9b8e6d
  have hBridge3 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge10 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (910865841370797187921217030940896607309259910354056363205649785786908312890625 : Int) * (30893250358416393025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02AtanP4 * (q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F02AtanP4 * (q11EdgeS001G016082F02AtanDown ^ 2)) = q11EdgeS001G016082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02AtanDown ^ 2) 4 q11EdgeS001G016082F02AtanP4 q11EdgeS001G016082F02AtanP5 q11EdgeS001G016082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64dba1b9f93d869e : q11EdgeS001G016082F02AtanP6 = N3.frac (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanP6_exact : (q11EdgeS001G016082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G016082F02AtanP6 = N3.frac (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_64dba1b9f93d869e
  have hBridge2 : q11EdgeS001G016082F02AtanP5 = N3.frac (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b50314100bfc709f
  have hBridge3 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5558169695 : Int) * (5558169695 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30893250358416393025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F02AtanDown ^ 2) = (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanDown) := pow_two q11EdgeS001G016082F02AtanDown
  have hBridge10 : (q11EdgeS001G016082F02AtanDown ^ 2) = N3.frac (30893250358416393025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28139606480397629619550087704650560211792777676790239493938672622479727760315889553895923837890625 : Int) * (30893250358416393025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F02AtanP5 * (q11EdgeS001G016082F02AtanDown ^ 2)) = N3.frac (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F02AtanP5 * (q11EdgeS001G016082F02AtanDown ^ 2)) = q11EdgeS001G016082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F02AtanDown ^ 2) 5 q11EdgeS001G016082F02AtanP5 q11EdgeS001G016082F02AtanP6 q11EdgeS001G016082F02AtanP5_exact hBridge19
def q11EdgeS001G016082F02AtanSeries : QI := ⟨((716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Rat) / (693 * 2 ^ 494)), ((716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Rat) / (693 * 2 ^ 494))⟩
def q11EdgeS001G016082F02AtanShifted : QI := ⟨((716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Rat) / (693 * 2 ^ 494)), ((716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Rat) / (693 * 2 ^ 494))⟩
def q11EdgeS001G016082F02AtanPositive : QI := ⟨((5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601 : Rat) / (66089630126953125 * 2 ^ 494)), ((5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS001G016082F02AtanValue : QI := ⟨((1704879176737 : Rat) / 1099511627776), ((1704879176739 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4cc544ac04981bec : q11EdgeS001G016082F02AtanSeries.lo = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2447033cecb6b13f : q11EdgeS001G016082F02AtanSeries.hi = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanSeries_exact : atser q11EdgeS001G016082F02AtanRatio = q11EdgeS001G016082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082F02AtanRatio q11EdgeS001G016082F02AtanDown q11EdgeS001G016082F02AtanUp q11EdgeS001G016082F02AtanH0 q11EdgeS001G016082F02AtanP6 q11EdgeS001G016082F02AtanSeries
    q11EdgeS001G016082F02AtanDown_exact q11EdgeS001G016082F02AtanUp_exact q11EdgeS001G016082F02AtanH0_exact q11EdgeS001G016082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02AtanDown = N3.frac (5558169695) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G016082F02AtanUp = N3.frac (22232678781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082F02AtanH0 = N3.frac (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_569843fee4d973b4
  have hBridge7 : q11EdgeS001G016082F02AtanP6 = N3.frac (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_64dba1b9f93d869e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5558169695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5558169695 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (5558169695 : Int) * (1706366858696119839770798392512639146387099165627071095087961434966966612751697506046285758988690145844234159880200193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (9484276562557120507502307371218465807919443321348172232328370607162107153073285637913544772921011416376552497929913543265751135 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanH0) = N3.frac (9484276562557120507502307371218465807919443321348172232328370607162107153073285637913544772921011416376552497929913543265751135) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5558169695 : Int) * (869323907986240327091199522980741377686222538119847509907017796937822241536880409997278117606567909008122636962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4831849800508089463025192689830012794088111330403718707586398586765467382207258919686046265767471684808464749610625511474609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) = N3.frac (4831849800508089463025192689830012794088111330403718707586398586765467382207258919686046265767471684808464749610625511474609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4831849800508089463025192689830012794088111330403718707586398586765467382207258919686046265767471684808464749610625511474609375 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (371680753885237651001937899217693291852931640800286054429722968212728260169789147668157405059036283446804980739278885498046875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) / (13 : Rat)) = N3.frac (371680753885237651001937899217693291852931640800286054429722968212728260169789147668157405059036283446804980739278885498046875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((9484276562557120507502307371218465807919443321348172232328370607162107153073285637913544772921011416376552497929913543265751135 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (371680753885237651001937899217693291852931640800286054429722968212728260169789147668157405059036283446804980739278885498046875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanH0) - ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) / (13 : Rat))) = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((9484276562557120507502307371218465807919443321348172232328370607162107153073285637913544772921011416376552497929913543265751135 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (371680753885237651001937899217693291852931640800286054429722968212728260169789147668157405059036283446804980739278885498046875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (716611676052574045009228410657752589625555350872361656303378968230891289059315051286459099423188189797025779869879363871501631682718012387890619203735 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanH0) + ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) / (13 : Rat))) = N3.frac (716611676052574045009228410657752589625555350872361656303378968230891289059315051286459099423188189797025779869879363871501631682718012387890619203735) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22232678781 : Int) * 274877906944 - (5558169695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G016082F02AtanUp - q11EdgeS001G016082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((716611676052574045009228410657752589625555350872361656303378968230891289059315051286459099423188189797025779869879363871501631682718012387890619203735 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 494 : Nat) : Int)) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * ((693 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanH0) + ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F02AtanUp - q11EdgeS001G016082F02AtanDown)) = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082F02AtanSeries.lo = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4cc544ac04981bec
  have hBridge52 : q11EdgeS001G016082F02AtanSeries.hi = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2447033cecb6b13f
  have hInt53 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanH0) - ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) / (13 : Rat))) = q11EdgeS001G016082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanH0) + ((q11EdgeS001G016082F02AtanDown * q11EdgeS001G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F02AtanUp - q11EdgeS001G016082F02AtanDown)) = q11EdgeS001G016082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0853e03ee25b2219 : q11EdgeS001G016082F02AtanShifted.lo = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c87ee73f8941989 : q11EdgeS001G016082F02AtanShifted.hi = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanShifted_exact : atanS q11EdgeS001G016082F02AtanReduced = q11EdgeS001G016082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082F02AtanReduced q11EdgeS001G016082F02AtanRatio q11EdgeS001G016082F02AtanIndex q11EdgeS001G016082F02AtanSeries q11EdgeS001G016082F02AtanShifted
    q11EdgeS001G016082F02AtanIndex_exact q11EdgeS001G016082F02AtanRatio_exact q11EdgeS001G016082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02AtanSeries.lo = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4cc544ac04981bec
  have hBridge5 : q11EdgeS001G016082F02AtanSeries.hi = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2447033cecb6b13f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 494 : Nat) : Int) + (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * 1) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * 1 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082F02AtanSeries.lo) = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 494 : Nat) : Int) + (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * 1) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * 1 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082F02AtanSeries.hi) = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082F02AtanShifted.lo = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0853e03ee25b2219
  have hBridge17 : q11EdgeS001G016082F02AtanShifted.hi = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c87ee73f8941989
  have hInt18 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082F02AtanSeries.lo) = q11EdgeS001G016082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082F02AtanSeries.hi) = q11EdgeS001G016082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b99a6eb0afb7c713 : q11EdgeS001G016082F02AtanPositive.lo = N3.frac (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0786fa791a6d917 : q11EdgeS001G016082F02AtanPositive.hi = N3.frac (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F02AtanPositive_exact : atanP q11EdgeS001G016082F02AtanMagnitude = q11EdgeS001G016082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082F02AtanMagnitude q11EdgeS001G016082F02AtanReduced q11EdgeS001G016082F02AtanShifted q11EdgeS001G016082F02AtanPositive
    q11EdgeS001G016082F02AtanReduced_exact q11EdgeS001G016082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02AtanMagnitude = N3.frac (383657676819871746581) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (383657676819871746581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375899925401121746580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082F02AtanShifted.lo = N3.frac (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0853e03ee25b2219
  have hBridge24 : q11EdgeS001G016082F02AtanShifted.hi = N3.frac (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c87ee73f8941989
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 494 : Nat) : Int) - (716611676084810796109187167467396199153004127980014357932582898840495942373374764992864524118551415278282621529630303229782749206426139039322936426647 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601 : Int) * 100000000000000000000 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F02AtanShifted.hi) = N3.frac (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 494 : Nat) : Int) - (716611676052574045008713261132867650241266664944045933400870804976742092587875455252516258054592862038357713706467539582644359979413371852590326234985 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007 : Int) * 200000000000000000000 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F02AtanShifted.lo) = N3.frac (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082F02AtanPositive.lo = N3.frac (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b99a6eb0afb7c713
  have hBridge46 : q11EdgeS001G016082F02AtanPositive.hi = N3.frac (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0786fa791a6d917
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F02AtanShifted.hi) = q11EdgeS001G016082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F02AtanShifted.lo) = q11EdgeS001G016082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082F02AtanValue_exact : atanI q11EdgeS001G016082F02AtanArgument = q11EdgeS001G016082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082F02AtanArgument q11EdgeS001G016082F02AtanMagnitude q11EdgeS001G016082F02AtanPositive q11EdgeS001G016082F02AtanValue
    q11EdgeS001G016082F02AtanMagnitude_exact q11EdgeS001G016082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02AtanArgument = N3.frac (383657676819871746581) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (383657676819871746581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383657676819871746581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F02AtanPositive.lo = N3.frac (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b99a6eb0afb7c713
  have hBridge10 : q11EdgeS001G016082F02AtanPositive.hi = N3.frac (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0786fa791a6d917
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1704879176737 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1093343392412940735534752092128620009635766791934743905190317302911737994125961240909475457908396274558373254868776003968011023906286450241066697582414229099696357376 rfl
  have hInt13 : (5241371696089142936649585404349969359104858704872369900343011856252177596586800022852323217040431032440045993016666377568850056893518067682418784367380186260545464601 : Int) * 1099511627776 < ((1704879176737 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2286924959726094602508133658256792880807637134419670169099363592432609841814816219627043494315041125463126843986122104885966237258942896192150633617585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS001G016082F02AtanPositive.lo) = N3.frac (1704879176737) 1099511627776 := root129_rdn_cert (1704879176737 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1704879176739 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1093343411050179869255766692120207970746028270443184911769649308360218740213091069683033007743106666354273112198440412770917365783893331818424643528171266622128914431 rfl
  have hInt17 : (5241371696092217272823377034114064246346500732867076546297352908272994795760118707570090742702369736602920401039117293707058981531298872236043510970110133957067020007 : Int) * 1099511627776 ≤ (1704879176739 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2286924941088855468787119058265204919697375655911229162520031586984129095727686390853485944480330733667226986656457696083059895381336014614792687671828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS001G016082F02AtanPositive.hi) = N3.frac (1704879176739) 1099511627776 := root129_rup_cert (1704879176739 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082F02AtanValue.lo = N3.frac (1704879176737) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082F02AtanValue.hi = N3.frac (1704879176739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704879176737 : Int) * 1099511627776 = (1704879176737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082F02AtanPositive.lo) = q11EdgeS001G016082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704879176739 : Int) * 1099511627776 = (1704879176739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082F02AtanPositive.hi) = q11EdgeS001G016082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082F02 : EV := ⟨⟨((1673722074917 : Rat) / 549755813888), ((836861037487 : Rat) / 274877906944)⟩, ⟨((3495933430399 : Rat) / 2199023255552), ((3495933430445 : Rat) / 2199023255552)⟩, ⟨((1704879176737 : Rat) / 1099511627776), ((1704879176739 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082F02AtU_exact : edge q11EdgeS001G016082F02U q11EdgeS001G016082Y = q11EdgeS001G016082F02 := by
  refine q11Edge082_exact q11EdgeS001G016082F02U q11EdgeS001G016082Y q11EdgeS001G016082F02LogArgument q11EdgeS001G016082F02AtanArgument q11EdgeS001G016082F02LogValue q11EdgeS001G016082F02AtanValue q11EdgeS001G016082F02
    q11EdgeS001G016082F02LogArgument_exact q11EdgeS001G016082F02AtanArgument_exact q11EdgeS001G016082F02LogValue_exact q11EdgeS001G016082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F02U = N3.frac (383657676819871746581) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (383657676819871746581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383657676819871746581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082F02LogValue.lo = N3.frac (3495933430399) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082F02LogValue.hi = N3.frac (3495933430445) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495933430399 : Int) * (2199023255552 : Int) = (3495933430399 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) = N3.frac (3495933430399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3495933430445 : Int) * (2199023255552 : Int) = (3495933430445 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) = N3.frac (3495933430445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082F02AtanValue.lo = N3.frac (1704879176737) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082F02AtanValue.hi = N3.frac (1704879176739) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495933430399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296910174847 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296910174847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (383657676819871746581 : Int) * (1296910174847 : Int) * (172121720120779408653355581440000 : Int) = (497569544725853685782479984448107 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) - (1 : Rat))) = N3.frac (497569544725853685782479984448107) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1704879176737 : Int) * (1075760750754871304083472384 : Int) = (165325360651609921820234375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.lo) = N3.frac (165325360651609921820234375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((497569544725853685782479984448107 : Int) * 1075760750754871304083472384 + (165325360651609921820234375 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (524021602430111273273717484448107 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.lo)) = N3.frac (524021602430111273273717484448107) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3495933430445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296910174893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) - (1 : Rat)) = N3.frac (1296910174893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (383657676819871746581 : Int) * (1296910174893 : Int) * (172121720120779408653355581440000 : Int) = (497569544743501938916194084790833 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) - (1 : Rat))) = N3.frac (497569544743501938916194084790833) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1704879176739 : Int) * (1075760750754871304083472384 : Int) = (165325360651803865605703125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.hi) = N3.frac (165325360651803865605703125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((497569544743501938916194084790833 : Int) * 1075760750754871304083472384 + (165325360651803865605703125 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (524021602447790557413106584790833 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.hi)) = N3.frac (524021602447790557413106584790833) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3347444149834 : Int) * 172121720120779408653355581440000 ≤ (524021602430111273273717484448107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51443956907938599570543090860032 rfl
  have hInt80 : (524021602430111273273717484448107 : Int) * 1099511627776 < ((3347444149834 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120677763212840809082812490579967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.lo))) = N3.frac (3347444149834) 1099511627776 := root129_rdn_cert (3347444149834 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3347444149948 : Int)-1) * 172121720120779408653355581440000 < (524021602447790557413106584790833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40268065273994417804226129297407 rfl
  have hInt84 : (524021602447790557413106584790833 : Int) * 1099511627776 ≤ (3347444149948 : Int) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131853654846784990849129452142592 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.hi))) = N3.frac (3347444149948) 1099511627776 := root129_rup_cert (3347444149948 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082F02.g.lo = N3.frac (1673722074917) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3347444149834 : Int) * 549755813888 = (1673722074917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.lo))) = q11EdgeS001G016082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082F02.g.hi = N3.frac (836861037487) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3347444149948 : Int) * 274877906944 = (836861037487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F02AtanValue.hi))) = q11EdgeS001G016082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082F02.l.lo = N3.frac (3495933430399) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495933430399 : Int) * 2199023255552 = (3495933430399 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.lo) = q11EdgeS001G016082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082F02.l.hi = N3.frac (3495933430445) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3495933430445 : Int) * 2199023255552 = (3495933430445 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F02LogValue.hi) = q11EdgeS001G016082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082F02.a.lo = N3.frac (1704879176737) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704879176737 : Int) * 1099511627776 = (1704879176737 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082F02AtanValue.lo = q11EdgeS001G016082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082F02.a.hi = N3.frac (1704879176739) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704879176739 : Int) * 1099511627776 = (1704879176739 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082F02AtanValue.hi = q11EdgeS001G016082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082F02_exact : edge (q11EdgeS001G016082X + frequencyEdge 2) q11EdgeS001G016082Y = q11EdgeS001G016082F02 := by
  rw [q11EdgeS001G016082F02U_exact]
  exact q11EdgeS001G016082F02AtU_exact

end Li2Lean.P0.Q11Data
end
