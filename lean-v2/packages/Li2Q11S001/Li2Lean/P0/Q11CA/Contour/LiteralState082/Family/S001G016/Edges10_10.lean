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
def q11EdgeS001G016082F01U : Rat := ((305385780564925901581 : Rat) / 78271896254945845000)
def q11EdgeS001G016082F01LogArgument : Rat := ((93320657678324192150026673137105698299561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082F01AtanArgument : Rat := ((16072935819206626399 : Rat) / 408302706250000000)
theorem q11EdgeS001G016082F01U_exact : q11EdgeS001G016082X + frequencyEdge 1 = q11EdgeS001G016082F01U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 2 + (3 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (305385780564925901581 : Int) * 78271896254945845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G016082X + frequencyEdge 1) = N3.frac (305385780564925901581) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082F01U = N3.frac (305385780564925901581) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305385780564925901581 : Int) * 78271896254945845000 = (305385780564925901581 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X + frequencyEdge 1) = q11EdgeS001G016082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082F01LogArgument_exact : q11EdgeS001G016082F01U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082F01LogArgument := by
  have hBridge1 : q11EdgeS001G016082F01U = N3.frac (305385780564925901581) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305385780564925901581 : Int) * (305385780564925901581 : Int) * (6126489743345005395941623882764025000000 : Int) = (93260474971249074512175110637105698299561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082F01U * q11EdgeS001G016082F01U) = N3.frac (93260474971249074512175110637105698299561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01U ^ 2) = (q11EdgeS001G016082F01U * q11EdgeS001G016082F01U) := pow_two q11EdgeS001G016082F01U
  have hBridge8 : (q11EdgeS001G016082F01U ^ 2) = N3.frac (93260474971249074512175110637105698299561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93260474971249074512175110637105698299561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (93320657678324192150026673137105698299561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082F01U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (93320657678324192150026673137105698299561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082F01LogArgument = N3.frac (93320657678324192150026673137105698299561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93320657678324192150026673137105698299561 : Int) * 6126489743345005395941623882764025000000 = (93320657678324192150026673137105698299561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082F01U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082F01AtanArgument_exact : q11EdgeS001G016082F01U / q11EdgeS001G016082Y = q11EdgeS001G016082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G016082F01U = N3.frac (305385780564925901581) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408302706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305385780564925901581 : Int) * 15654379250989169 * (408302706250000000 : Int) = (16072935819206626399 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082F01U / q11EdgeS001G016082Y) = N3.frac (16072935819206626399) (408302706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082F01AtanArgument = N3.frac (16072935819206626399) (408302706250000000) := rfl
  have hInt10 : (408302706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408302706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16072935819206626399 : Int) * 408302706250000000 = (16072935819206626399 : Int) * 408302706250000000 := rfl
  have hBridge13 : (q11EdgeS001G016082F01U / q11EdgeS001G016082Y) = q11EdgeS001G016082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082F01LogK : Int := 4
def q11EdgeS001G016082F01LogDown : Rat := ((1046757120793 : Rat) / 1099511627776)
def q11EdgeS001G016082F01LogUp : Rat := ((523378560397 : Rat) / 549755813888)
def q11EdgeS001G016082F01LogY : Rat := ((-52754506983 : Rat) / 2146268748569)
theorem q11EdgeS001G016082F01LogK_exact : logRed q11EdgeS001G016082F01LogArgument = q11EdgeS001G016082F01LogK := by
  have hBridge1 : q11EdgeS001G016082F01LogArgument = N3.frac (93320657678324192150026673137105698299561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-316943593490265926248022010333782561959 : Int) * 93320657678324192150026673137105698299561 + (4827786518955971416876655522080574394897 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082F01LogArgument.num = (93320657678324192150026673137105698299561 : Int) ∧ q11EdgeS001G016082F01LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (-316943593490265926248022010333782561959) (4827786518955971416876655522080574394897) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93320657678324192150026673137105698299561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93320657678324192150026673137105698299561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93320657678324192150026673137105698299561 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (93320657678324192150026673137105698299561 : Int) * 1 * (98023835893520086335065982124224400000000 : Int) = (93320657678324192150026673137105698299561 : Int) * 6126489743345005395941623882764025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082F01LogArgument / pow2z (4 : Int)) = N3.frac (93320657678324192150026673137105698299561) (98023835893520086335065982124224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98023835893520086335065982124224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98023835893520086335065982124224399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93320657678324192150026673137105698299561 : Int) * 3 ≤ (4 : Int) * 98023835893520086335065982124224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112133370539107768890183909085580505101317 rfl
  have hBridge42 : (q11EdgeS001G016082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98023835893520086335065982124224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98023835893520086335065982124224399999999 rfl
  have hInt45 : (2 : Int) * 98023835893520086335065982124224400000000 ≤ (93320657678324192150026673137105698299561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83914301247932403779948055162868294898683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G016082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93320657678324192150026673137105698299561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G016082F01LogDown_exact : rdn (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK) = q11EdgeS001G016082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogArgument = N3.frac (93320657678324192150026673137105698299561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98023835893520086335065982124224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93320657678324192150026673137105698299561 : Int) * 1 * (98023835893520086335065982124224400000000 : Int) = (93320657678324192150026673137105698299561 : Int) * 6126489743345005395941623882764025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK) = N3.frac (93320657678324192150026673137105698299561) (98023835893520086335065982124224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98023835893520086335065982124224400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046757120793 : Int) * 98023835893520086335065982124224400000000 ≤ (93320657678324192150026673137105698299561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34491404909577660765039760477521176206336 rfl
  have hInt18 : (93320657678324192150026673137105698299561 : Int) * 1099511627776 < ((1046757120793 : Int)+1) * 98023835893520086335065982124224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63532430983942425570026221646703223793663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK)) = N3.frac (1046757120793) 1099511627776 := root129_rdn_cert (1046757120793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F01LogDown = N3.frac (1046757120793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046757120793 : Int) * 1099511627776 = (1046757120793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK)) = q11EdgeS001G016082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F01LogUp_exact : rup (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK) = q11EdgeS001G016082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogArgument = N3.frac (93320657678324192150026673137105698299561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98023835893520086335065982124224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93320657678324192150026673137105698299561 : Int) * 1 * (98023835893520086335065982124224400000000 : Int) = (93320657678324192150026673137105698299561 : Int) * 6126489743345005395941623882764025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK) = N3.frac (93320657678324192150026673137105698299561) (98023835893520086335065982124224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98023835893520086335065982124224400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046757120794 : Int)-1) * 98023835893520086335065982124224400000000 < (93320657678324192150026673137105698299561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34491404909577660765039760477521176206335 rfl
  have hInt18 : (93320657678324192150026673137105698299561 : Int) * 1099511627776 ≤ (1046757120794 : Int) * 98023835893520086335065982124224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63532430983942425570026221646703223793664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK)) = N3.frac (1046757120794) 1099511627776 := root129_rup_cert (1046757120794 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F01LogUp = N3.frac (523378560397) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046757120794 : Int) * 549755813888 = (523378560397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082F01LogArgument / pow2z q11EdgeS001G016082F01LogK)) = q11EdgeS001G016082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F01LogY_exact : logCoordinate q11EdgeS001G016082F01LogDown = q11EdgeS001G016082F01LogY := by
  have hBridge1 : q11EdgeS001G016082F01LogDown = N3.frac (1046757120793) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046757120793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-52754506983 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082F01LogDown - (1 : Rat)) = N3.frac (-52754506983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046757120793 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2146268748569 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082F01LogDown + (1 : Rat)) = N3.frac (2146268748569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52754506983 : Int) * 1099511627776 * (2146268748569 : Int) = (-52754506983 : Int) * 1099511627776 * (2146268748569 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082F01LogDown - (1 : Rat)) / (q11EdgeS001G016082F01LogDown + (1 : Rat))) = N3.frac (-52754506983) (2146268748569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082F01LogDown = ((q11EdgeS001G016082F01LogDown - (1 : Rat)) / (q11EdgeS001G016082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082F01LogDown = N3.frac (-52754506983) (2146268748569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt23 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52754506983 : Int) * 2146268748569 = (-52754506983 : Int) * 2146268748569 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082F01LogDown = q11EdgeS001G016082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082F01LogH0 : Rat := ((798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492 : Rat) / 798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385)
def q11EdgeS001G016082F01LogH1 : Rat := ((173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489 : Rat) / 520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355)
def q11EdgeS001G016082F01LogH2 : Rat := ((7529788897528778619171563475513556938514828663613091871052995040716867682912 : Rat) / 37632696769846770635073192681727308585963313678500235135982382803068174751185)
def q11EdgeS001G016082F01LogH3 : Rat := ((233524914228873137218368393094395534928206885129815 : Rat) / 1633906245735925478911597516665496536876068008710317)
def q11EdgeS001G016082F01LogH4 : Rat := ((50696212293986529296885972 : Rat) / 456040484567310192615228339)
def q11EdgeS001G016082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F01LogP1 : Rat := ((2783038007019395762289 : Rat) / 4606469541083941339547761)
def q11EdgeS001G016082F01LogP2 : Rat := ((7745300548514490336250424831640771394519521 : Rat) / 21219561632934097128722045670980474504884000113121)
def q11EdgeS001G016082F01LogP3 : Rat := ((21555465802304000004314990542986743881355985694243338666686143569 : Rat) / 97747264337264339311878422549941061262242373190909701651902292994982272081)
def q11EdgeS001G016082F01LogP4 : Rat := ((59989680586818864870866939733575224049839460804428398533473070725286393627034450069441 : Rat) / 450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641)
def q11EdgeS001G016082F01LogP5 : Rat := ((166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449 : Rat) / 2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801)
def q11EdgeS001G016082F01LogP6 : Rat := ((464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761 : Rat) / 9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561)
theorem q11EdgeS001G016082F01LogH6_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 6 0 = q11EdgeS001G016082F01LogH6 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082F01LogH5_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 5 1 = q11EdgeS001G016082F01LogH5 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2783038007019395762289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4606469541083941339547761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH6)) = q11EdgeS001G016082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 5 0 q11EdgeS001G016082F01LogH6 q11EdgeS001G016082F01LogH5 q11EdgeS001G016082F01LogH6_exact hBridge32
theorem q11EdgeS001G016082F01LogH4_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 4 2 = q11EdgeS001G016082F01LogH4 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH4 = N3.frac (50696212293986529296885972) (456040484567310192615228339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50671164951923354735025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2783038007019395762289 : Int) * (1 : Int) * (50671164951923354735025371 : Int) = (2783038007019395762289 : Int) * 4606469541083941339547761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH5) = N3.frac (2783038007019395762289) (50671164951923354735025371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50671164951923354735025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456040484567310192615228339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50671164951923354735025371 + (2783038007019395762289 : Int) * 9) * (456040484567310192615228339 : Int) = (50696212293986529296885972 : Int) * 9 * 50671164951923354735025371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH5)) = N3.frac (50696212293986529296885972) (456040484567310192615228339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456040484567310192615228339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456040484567310192615228339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50696212293986529296885972 : Int) * 456040484567310192615228339 = (50696212293986529296885972 : Int) * 456040484567310192615228339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH5)) = q11EdgeS001G016082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 4 1 q11EdgeS001G016082F01LogH5 q11EdgeS001G016082F01LogH4 q11EdgeS001G016082F01LogH5_exact hBridge32
theorem q11EdgeS001G016082F01LogH3_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 3 3 = q11EdgeS001G016082F01LogH3 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH3 = N3.frac (233524914228873137218368393094395534928206885129815) (1633906245735925478911597516665496536876068008710317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F01LogH4 = N3.frac (50696212293986529296885972) (456040484567310192615228339) := rfl
  have hInt19 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456040484567310192615228339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233415177962275068415942502380785219553724001244331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2783038007019395762289 : Int) * (50696212293986529296885972 : Int) * (233415177962275068415942502380785219553724001244331 : Int) = (15676609514009828917984387658616482068983412212 : Int) * 4606469541083941339547761 * 456040484567310192615228339 := rfl
  have hBridge23 : ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH4) = N3.frac (15676609514009828917984387658616482068983412212) (233415177962275068415942502380785219553724001244331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233415177962275068415942502380785219553724001244331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1633906245735925478911597516665496536876068008710317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233415177962275068415942502380785219553724001244331 + (15676609514009828917984387658616482068983412212 : Int) * 7) * (1633906245735925478911597516665496536876068008710317 : Int) = (233524914228873137218368393094395534928206885129815 : Int) * 7 * 233415177962275068415942502380785219553724001244331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH4)) = N3.frac (233524914228873137218368393094395534928206885129815) (1633906245735925478911597516665496536876068008710317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1633906245735925478911597516665496536876068008710317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1633906245735925478911597516665496536876068008710317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233524914228873137218368393094395534928206885129815 : Int) * 1633906245735925478911597516665496536876068008710317 = (233524914228873137218368393094395534928206885129815 : Int) * 1633906245735925478911597516665496536876068008710317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH4)) = q11EdgeS001G016082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 3 2 q11EdgeS001G016082F01LogH4 q11EdgeS001G016082F01LogH3 q11EdgeS001G016082F01LogH4_exact hBridge32
theorem q11EdgeS001G016082F01LogH2_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 2 4 = q11EdgeS001G016082F01LogH2 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH2 = N3.frac (7529788897528778619171563475513556938514828663613091871052995040716867682912) (37632696769846770635073192681727308585963313678500235135982382803068174751185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F01LogH3 = N3.frac (233524914228873137218368393094395534928206885129815) (1633906245735925478911597516665496536876068008710317) := rfl
  have hInt19 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1633906245735925478911597516665496536876068008710317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7526539353969354127014638536345461717192662735700047027196476560613634950237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2783038007019395762289 : Int) * (233524914228873137218368393094395534928206885129815 : Int) * (7526539353969354127014638536345461717192662735700047027196476560613634950237 : Int) = (649908711884898431384987833619044264433185582608968771303696020646546535 : Int) * 4606469541083941339547761 * 1633906245735925478911597516665496536876068008710317 := rfl
  have hBridge23 : ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH3) = N3.frac (649908711884898431384987833619044264433185582608968771303696020646546535) (7526539353969354127014638536345461717192662735700047027196476560613634950237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7526539353969354127014638536345461717192662735700047027196476560613634950237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37632696769846770635073192681727308585963313678500235135982382803068174751185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7526539353969354127014638536345461717192662735700047027196476560613634950237 + (649908711884898431384987833619044264433185582608968771303696020646546535 : Int) * 5) * (37632696769846770635073192681727308585963313678500235135982382803068174751185 : Int) = (7529788897528778619171563475513556938514828663613091871052995040716867682912 : Int) * 5 * 7526539353969354127014638536345461717192662735700047027196476560613634950237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH3)) = N3.frac (7529788897528778619171563475513556938514828663613091871052995040716867682912) (37632696769846770635073192681727308585963313678500235135982382803068174751185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37632696769846770635073192681727308585963313678500235135982382803068174751185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37632696769846770635073192681727308585963313678500235135982382803068174751185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7529788897528778619171563475513556938514828663613091871052995040716867682912 : Int) * 37632696769846770635073192681727308585963313678500235135982382803068174751185 = (7529788897528778619171563475513556938514828663613091871052995040716867682912 : Int) * 37632696769846770635073192681727308585963313678500235135982382803068174751185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH3)) = q11EdgeS001G016082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 2 3 q11EdgeS001G016082F01LogH3 q11EdgeS001G016082F01LogH2 q11EdgeS001G016082F01LogH3_exact hBridge32
theorem q11EdgeS001G016082F01LogH1_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 1 5 = q11EdgeS001G016082F01LogH1 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH1 = N3.frac (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489) (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F01LogH2 = N3.frac (7529788897528778619171563475513556938514828663613091871052995040716867682912) (37632696769846770635073192681727308585963313678500235135982382803068174751185) := rfl
  have hInt19 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37632696769846770635073192681727308585963313678500235135982382803068174751185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173353871419147175145333524761282915355695302815547589148647015407913923929019918039576887206598846785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2783038007019395762289 : Int) * (7529788897528778619171563475513556938514828663613091871052995040716867682912 : Int) * (173353871419147175145333524761282915355695302815547589148647015407913923929019918039576887206598846785 : Int) = (20955688686655265268986259575601200106924865926504552825384231383296817419465360678114427379305568 : Int) * 4606469541083941339547761 * 37632696769846770635073192681727308585963313678500235135982382803068174751185 := rfl
  have hBridge23 : ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH2) = N3.frac (20955688686655265268986259575601200106924865926504552825384231383296817419465360678114427379305568) (173353871419147175145333524761282915355695302815547589148647015407913923929019918039576887206598846785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173353871419147175145333524761282915355695302815547589148647015407913923929019918039576887206598846785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173353871419147175145333524761282915355695302815547589148647015407913923929019918039576887206598846785 + (20955688686655265268986259575601200106924865926504552825384231383296817419465360678114427379305568 : Int) * 3) * (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 : Int) = (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489 : Int) * 3 * 173353871419147175145333524761282915355695302815547589148647015407913923929019918039576887206598846785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH2)) = N3.frac (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489) (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489 : Int) * 520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 = (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489 : Int) * 520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH2)) = q11EdgeS001G016082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 1 4 q11EdgeS001G016082F01LogH2 q11EdgeS001G016082F01LogH1 q11EdgeS001G016082F01LogH2_exact hBridge32
theorem q11EdgeS001G016082F01LogH0_exact : hsum (q11EdgeS001G016082F01LogY ^ 2) 0 6 = q11EdgeS001G016082F01LogH0 := by
  have hBridge1 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt2 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge6 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge8 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F01LogH0 = N3.frac (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492) (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F01LogH1 = N3.frac (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489) (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355) := rfl
  have hInt19 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2783038007019395762289 : Int) * (173416738485207140941140483540009718956016077413327102807123168102063814381278314121611230488736763489 : Int) * (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) = (160875124752558210114530823755608211187759216824654720173130427214980558715647651493125589440281680490763084659842619422107 : Int) * 4606469541083941339547761 * 520061614257441525436000574283848746067085908446642767445941046223741771787059754118730661619796540355 := rfl
  have hBridge23 : ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH1) = N3.frac (160875124752558210114530823755608211187759216824654720173130427214980558715647651493125589440281680490763084659842619422107) (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 + (160875124752558210114530823755608211187759216824654720173130427214980558715647651493125589440281680490763084659842619422107 : Int) * 1) * (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) = (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492 : Int) * 1 * 798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH1)) = N3.frac (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492) (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492 : Int) * 798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 = (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492 : Int) * 798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F01LogY ^ 2) * q11EdgeS001G016082F01LogH1)) = q11EdgeS001G016082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 0 5 q11EdgeS001G016082F01LogH1 q11EdgeS001G016082F01LogH0 q11EdgeS001G016082F01LogH1_exact hBridge32
theorem q11EdgeS001G016082F01LogP0_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F01LogP0 := by
  have hBridge1 : q11EdgeS001G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082F01LogP1_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F01LogP1 := by
  have hBridge1 : q11EdgeS001G016082F01LogP1 = N3.frac (2783038007019395762289) (4606469541083941339547761) := rfl
  have hBridge2 : q11EdgeS001G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt4 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge8 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge10 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2783038007019395762289 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 1 * 4606469541083941339547761 := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogP0 * (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2783038007019395762289 : Int) * 4606469541083941339547761 = (2783038007019395762289 : Int) * 4606469541083941339547761 := rfl
  have hBridge19 : (q11EdgeS001G016082F01LogP0 * (q11EdgeS001G016082F01LogY ^ 2)) = q11EdgeS001G016082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 0 q11EdgeS001G016082F01LogP0 q11EdgeS001G016082F01LogP1 q11EdgeS001G016082F01LogP0_exact hBridge19
theorem q11EdgeS001G016082F01LogP2_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F01LogP2 := by
  have hBridge1 : q11EdgeS001G016082F01LogP2 = N3.frac (7745300548514490336250424831640771394519521) (21219561632934097128722045670980474504884000113121) := rfl
  have hBridge2 : q11EdgeS001G016082F01LogP1 = N3.frac (2783038007019395762289) (4606469541083941339547761) := rfl
  have hBridge3 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt4 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge8 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge10 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge9.trans hBridge8
  have hInt11 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21219561632934097128722045670980474504884000113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2783038007019395762289 : Int) * (2783038007019395762289 : Int) * (21219561632934097128722045670980474504884000113121 : Int) = (7745300548514490336250424831640771394519521 : Int) * 4606469541083941339547761 * 4606469541083941339547761 := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogP1 * (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (7745300548514490336250424831640771394519521) (21219561632934097128722045670980474504884000113121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21219561632934097128722045670980474504884000113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21219561632934097128722045670980474504884000113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7745300548514490336250424831640771394519521 : Int) * 21219561632934097128722045670980474504884000113121 = (7745300548514490336250424831640771394519521 : Int) * 21219561632934097128722045670980474504884000113121 := rfl
  have hBridge19 : (q11EdgeS001G016082F01LogP1 * (q11EdgeS001G016082F01LogY ^ 2)) = q11EdgeS001G016082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 1 q11EdgeS001G016082F01LogP1 q11EdgeS001G016082F01LogP2 q11EdgeS001G016082F01LogP1_exact hBridge19
theorem q11EdgeS001G016082F01LogP3_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F01LogP3 := by
  have hBridge1 : q11EdgeS001G016082F01LogP3 = N3.frac (21555465802304000004314990542986743881355985694243338666686143569) (97747264337264339311878422549941061262242373190909701651902292994982272081) := rfl
  have hBridge2 : q11EdgeS001G016082F01LogP2 = N3.frac (7745300548514490336250424831640771394519521) (21219561632934097128722045670980474504884000113121) := rfl
  have hBridge3 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt4 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge8 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge10 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge9.trans hBridge8
  have hInt11 : (21219561632934097128722045670980474504884000113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97747264337264339311878422549941061262242373190909701651902292994982272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7745300548514490336250424831640771394519521 : Int) * (2783038007019395762289 : Int) * (97747264337264339311878422549941061262242373190909701651902292994982272081 : Int) = (21555465802304000004314990542986743881355985694243338666686143569 : Int) * 21219561632934097128722045670980474504884000113121 * 4606469541083941339547761 := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogP2 * (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (21555465802304000004314990542986743881355985694243338666686143569) (97747264337264339311878422549941061262242373190909701651902292994982272081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97747264337264339311878422549941061262242373190909701651902292994982272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97747264337264339311878422549941061262242373190909701651902292994982272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21555465802304000004314990542986743881355985694243338666686143569 : Int) * 97747264337264339311878422549941061262242373190909701651902292994982272081 = (21555465802304000004314990542986743881355985694243338666686143569 : Int) * 97747264337264339311878422549941061262242373190909701651902292994982272081 := rfl
  have hBridge19 : (q11EdgeS001G016082F01LogP2 * (q11EdgeS001G016082F01LogY ^ 2)) = q11EdgeS001G016082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 2 q11EdgeS001G016082F01LogP2 q11EdgeS001G016082F01LogP3 q11EdgeS001G016082F01LogP2_exact hBridge19
theorem q11EdgeS001G016082F01LogP4_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F01LogP4 := by
  have hBridge1 : q11EdgeS001G016082F01LogP4 = N3.frac (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441) (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641) := rfl
  have hBridge2 : q11EdgeS001G016082F01LogP3 = N3.frac (21555465802304000004314990542986743881355985694243338666686143569) (97747264337264339311878422549941061262242373190909701651902292994982272081) := rfl
  have hBridge3 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt4 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge8 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge10 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge9.trans hBridge8
  have hInt11 : (97747264337264339311878422549941061262242373190909701651902292994982272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21555465802304000004314990542986743881355985694243338666686143569 : Int) * (2783038007019395762289 : Int) * (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 : Int) = (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441 : Int) * 97747264337264339311878422549941061262242373190909701651902292994982272081 * 4606469541083941339547761 := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogP3 * (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441) (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441 : Int) * 450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 = (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441 : Int) * 450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 := rfl
  have hBridge19 : (q11EdgeS001G016082F01LogP3 * (q11EdgeS001G016082F01LogY ^ 2)) = q11EdgeS001G016082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 3 q11EdgeS001G016082F01LogP3 q11EdgeS001G016082F01LogP4 q11EdgeS001G016082F01LogP3_exact hBridge19
theorem q11EdgeS001G016082F01LogP5_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F01LogP5 := by
  have hBridge1 : q11EdgeS001G016082F01LogP5 = N3.frac (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449) (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801) := rfl
  have hBridge2 : q11EdgeS001G016082F01LogP4 = N3.frac (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441) (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641) := rfl
  have hBridge3 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt4 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge8 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge10 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge9.trans hBridge8
  have hInt11 : (450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59989680586818864870866939733575224049839460804428398533473070725286393627034450069441 : Int) * (2783038007019395762289 : Int) * (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 : Int) = (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449 : Int) * 450269795893888766611255908470864715209598189131292439347135104955620581633817968933965940796360641 * 4606469541083941339547761 := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogP4 * (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449) (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449 : Int) * 2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 = (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449 : Int) * 2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 := rfl
  have hBridge19 : (q11EdgeS001G016082F01LogP4 * (q11EdgeS001G016082F01LogY ^ 2)) = q11EdgeS001G016082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 4 q11EdgeS001G016082F01LogP4 q11EdgeS001G016082F01LogP5 q11EdgeS001G016082F01LogP4_exact hBridge19
theorem q11EdgeS001G016082F01LogP6_exact : (q11EdgeS001G016082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F01LogP6 := by
  have hBridge1 : q11EdgeS001G016082F01LogP6 = N3.frac (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761) (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561) := rfl
  have hBridge2 : q11EdgeS001G016082F01LogP5 = N3.frac (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449) (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801) := rfl
  have hBridge3 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hInt4 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge8 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge10 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge9.trans hBridge8
  have hInt11 : (2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166953561102070509744674817048054450368664995704881629099173243475947289313369996953834136961647717179110449 : Int) * (2783038007019395762289 : Int) * (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 : Int) = (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761 : Int) * 2074154100055281721262038088782361914661107463444512536731748434426025050441992888856695520020743844549815137228993600074801 * 4606469541083941339547761 := rfl
  have hBridge15 : (q11EdgeS001G016082F01LogP5 * (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761) (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761 : Int) * 9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 = (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761 : Int) * 9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 := rfl
  have hBridge19 : (q11EdgeS001G016082F01LogP5 * (q11EdgeS001G016082F01LogY ^ 2)) = q11EdgeS001G016082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01LogY ^ 2) 5 q11EdgeS001G016082F01LogP5 q11EdgeS001G016082F01LogP6 q11EdgeS001G016082F01LogP5_exact hBridge19
def q11EdgeS001G016082F01LogPositive : QI := ⟨((2994431456411 : Rat) / 1099511627776), ((2994431456413 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F01LogPositive_exact : logPos q11EdgeS001G016082F01LogArgument q11EdgeS001G016082F01LogK = q11EdgeS001G016082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082F01LogArgument q11EdgeS001G016082F01LogK q11EdgeS001G016082F01LogDown q11EdgeS001G016082F01LogUp q11EdgeS001G016082F01LogY q11EdgeS001G016082F01LogH0 q11EdgeS001G016082F01LogP6 q11EdgeS001G016082F01LogPositive
    q11EdgeS001G016082F01LogDown_exact q11EdgeS001G016082F01LogUp_exact q11EdgeS001G016082F01LogY_exact q11EdgeS001G016082F01LogH0_exact q11EdgeS001G016082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01LogDown = N3.frac (1046757120793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082F01LogUp = N3.frac (523378560397) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082F01LogY = N3.frac (-52754506983) (2146268748569) := rfl
  have hBridge7 : q11EdgeS001G016082F01LogH0 = N3.frac (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492) (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385) := rfl
  have hBridge8 : q11EdgeS001G016082F01LogP6 = N3.frac (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761) (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046757120793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046757120792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2146268748569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146268748568 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52754506983 : Int) * 1 < (0 : Int) * 2146268748569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52754506982 rfl
  have hBridge16 : q11EdgeS001G016082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082F01LogY) = N3.frac (52754506983) (2146268748569) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52754506983) (2146268748569))
  have hInt18 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52754506983 : Int) * (798710203646036020895999195004964945355714132642961981361896277681234624978882909861320900797426661832169590917822378648220492 : Int) * (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) = (-42135563015638159324627523449651801929438234629464926091559673031056399071509864695818413022721695100055570258114514053551218045737695636 : Int) * 2146268748569 * 798549328521283462685884664181209337144526373426137326641723147254019644420167262209827775207986380151678827833162536028798385 := rfl
  have hBridge22 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0) = N3.frac (-42135563015638159324627523449651801929438234629464926091559673031056399071509864695818413022721695100055570258114514053551218045737695636) (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-42135563015638159324627523449651801929438234629464926091559673031056399071509864695818413022721695100055570258114514053551218045737695636 : Int) * (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) = (-84271126031276318649255046899303603858876469258929852183119346062112798143019729391636826045443390200111140516229028107102436091475391272 : Int) * 1 * 1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) = N3.frac (-84271126031276318649255046899303603858876469258929852183119346062112798143019729391636826045443390200111140516229028107102436091475391272) (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20506584178552163348760356821520124891259134686447660449101077249055861792459063719176704724520247125984536450082718364981739980127665427286694371192569895777209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52754506983 : Int) * (464638105954297226597731678173231851616558473706456503890043398945916725924622228488610662028730319281892793850000670905280057761 : Int) * (20506584178552163348760356821520124891259134686447660449101077249055861792459063719176704724520247125984536450082718364981739980127665427286694371192569895777209 : Int) = (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * 2146268748569 * 9554527685419028938754751581263145355886440451933690380488551670677299491593622323228243559460977875940837227655696164684427889932741059469112070561 := rfl
  have hBridge32 : ((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) = N3.frac (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063) (20506584178552163348760356821520124891259134686447660449101077249055861792459063719176704724520247125984536450082718364981739980127665427286694371192569895777209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2146268748569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52754506983 : Int) * (-52754506983 : Int) * (4606469541083941339547761 : Int) = (2783038007019395762289 : Int) * 2146268748569 * 2146268748569 := rfl
  have hBridge37 : (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) = N3.frac (2783038007019395762289) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082F01LogY ^ 2) = (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogY) := pow_two q11EdgeS001G016082F01LogY
  have hBridge39 : (q11EdgeS001G016082F01LogY ^ 2) = N3.frac (2783038007019395762289) (4606469541083941339547761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4606469541083941339547761 - (2783038007019395762289 : Int) * 1) * (4606469541083941339547761 : Int) = (4603686503076921943785472 : Int) * 1 * 4606469541083941339547761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2)) = N3.frac (4603686503076921943785472) (4606469541083941339547761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20506584178552163348760356821520124891259134686447660449101077249055861792459063719176704724520247125984536450082718364981739980127665427286694371192569895777209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4606469541083941339547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20494194950173671978369310240429690788244054150423486779457354154556602786774171360858578806707093096141850999830180126301780461922266998150468893590736462675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4603686503076921943785472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * 4606469541083941339547761 * (20494194950173671978369310240429690788244054150423486779457354154556602786774171360858578806707093096141850999830180126301780461922266998150468893590736462675968 : Int) = (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * 20506584178552163348760356821520124891259134686447660449101077249055861792459063719176704724520247125984536450082718364981739980127665427286694371192569895777209 * (4603686503076921943785472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))) = N3.frac (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063) (20494194950173671978369310240429690788244054150423486779457354154556602786774171360858578806707093096141850999830180126301780461922266998150468893590736462675968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20494194950173671978369310240429690788244054150423486779457354154556602786774171360858578806707093096141850999830180126301780461922266998150468893590736462675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * (10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 : Int) = (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * 1 * 20494194950173671978369310240429690788244054150423486779457354154556602786774171360858578806707093096141850999830180126301780461922266998150468893590736462675968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2)))) = N3.frac (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063) (10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G016082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G016082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G016082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523378560397 : Int) * 1099511627776 - (1046757120793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G016082F01LogUp - q11EdgeS001G016082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046757120793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046757120793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046757120793 : Int) = (1 : Int) * 1099511627776 * (1046757120793 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082F01LogUp - q11EdgeS001G016082F01LogDown) / q11EdgeS001G016082F01LogDown) = N3.frac (1) (1046757120793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-84271126031276318649255046899303603858876469258929852183119346062112798143019729391636826045443390200111140516229028107102436091475391272 : Int) * 10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 - (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * 1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065) * (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) = (-193978922754640521433646482129667792492215182634761100764830590376593091002036241529947481420643640291154381388178842774040057237021992743954493134893897384949447 : Int) * 1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 * 10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) = N3.frac (-193978922754640521433646482129667792492215182634761100764830590376593091002036241529947481420643640291154381388178842774040057237021992743954493134893897384949447) (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-193978922754640521433646482129667792492215182634761100764830590376593091002036241529947481420643640291154381388178842774040057237021992743954493134893897384949447 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840) * (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 : Int) = (1024651625811156907183571055690396676407561011191345218549696635513208742548342518078076210383365581912148017743531070707420426222780680320933048599417807439397598389696503605737 : Int) * 3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogK : Rat) * L2.lo)) = N3.frac (1024651625811156907183571055690396676407561011191345218549696635513208742548342518078076210383365581912148017743531070707420426222780680320933048599417807439397598389696503605737) (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-84271126031276318649255046899303603858876469258929852183119346062112798143019729391636826045443390200111140516229028107102436091475391272 : Int) * 10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 + (24511754205133866919407569148150068399783753839575081526653061153865418757126980484439432705962906575180432938617239847827281738723317845063 : Int) * 1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065) * (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) = (-193978922754640521414772431391714714964271354390685548096997099920120278226513384441471108977655865318136018204587404711151123874286718061127486196076942644250937 : Int) * 1713901467995990316740548685732872983078200627381531737006870322678644850984614753488749944588662371822540018217894562120103484718758261065 * 10247097475086835989184655120214845394122027075211743389728677077278301393387085680429289403353546548070925499915090063150890230961133499075234446795368231337984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) = N3.frac (-193978922754640521414772431391714714964271354390685548096997099920120278226513384441471108977655865318136018204587404711151123874286718061127486196076942644250937) (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046757120793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-193978922754640521414772431391714714964271354390685548096997099920120278226513384441471108977655865318136018204587404711151123874286718061127486196076942644250937 : Int) * 1046757120793 + (1 : Int) * 3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840) * (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) = (-193978922750871612228924536828113645948044297108410817547170355126607020773345898104151319529774504465179798270193240848675807984990290596934102521706892017568057 : Int) * 3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 * 1046757120793 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogUp - q11EdgeS001G016082F01LogDown) / q11EdgeS001G016082F01LogDown)) = N3.frac (-193978922750871612228924536828113645948044297108410817547170355126607020773345898104151319529774504465179798270193240848675807984990290596934102521706892017568057) (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-193978922750871612228924536828113645948044297108410817547170355126607020773345898104151319529774504465179798270193240848675807984990290596934102521706892017568057 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840) * (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 : Int) = (1024651625811516338376017046769077465779768200218319052122523798918227754527338080261914553625694726177688683255534975394290378855866020901327103161878435086411954149132621452823 : Int) * 3945132527908431855836092221282715476736980423956521205045540674752146036454027986965276420291115421007306317467309674313092738920036397143965262016216769065123840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogUp - q11EdgeS001G016082F01LogDown) / q11EdgeS001G016082F01LogDown)) + ((q11EdgeS001G016082F01LogK : Rat) * L2.hi)) = N3.frac (1024651625811516338376017046769077465779768200218319052122523798918227754527338080261914553625694726177688683255534975394290378855866020901327103161878435086411954149132621452823) (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994431456411 : Int) * 376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 ≤ (1024651625811156907183571055690396676407561011191345218549696635513208742548342518078076210383365581912148017743531070707420426222780680320933048599417807439397598389696503605737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119601645673312927104651440245366309941579469626078205747712196988267723434720306362164664853214726251723145728339157987833246980267716069872197374760325296319066159742202150912 rfl
  have hInt115 : (1024651625811156907183571055690396676407561011191345218549696635513208742548342518078076210383365581912148017743531070707420426222780680320933048599417807439397598389696503605737 : Int) * 1099511627776 < ((2994431456411 : Int)+1) * 376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256635510995200547916338189622446369038006218388574161371651652151150500561826246960176912704455430323222906581394201760348357302114905422891823737320894287680933840257797849087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogK : Rat) * L2.lo))) = N3.frac (2994431456411) 1099511627776 := root129_rdn_cert (2994431456411 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994431456413 : Int)-1) * 376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 < (1024651625811516338376017046769077465779768200218319052122523798918227754527338080261914553625694726177688683255534975394290378855866020901327103161878435086411954149132621452823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138563264484559817969550623713681171939319104629538116389540977101503197670499891056150124265297691502534803346942992267331737370300618060752344342062153209885672095434720411647 rfl
  have hInt119 : (1024651625811516338376017046769077465779768200218319052122523798918227754527338080261914553625694726177688683255534975394290378855866020901327103161878435086411954149132621452823 : Int) * 1099511627776 ≤ (2994431456413 : Int) * 376237156668513475020989629867812678979585688014652367119363849139418223996546553322341577557670156574946052309733359748181604282382621492764021112081219584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237673892183953657051439006154131507040266583385114250729822872037915026326046662266191453292372465072411248962790367480849866912082003432011676770019066374114327904565279588352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogUp - q11EdgeS001G016082F01LogDown) / q11EdgeS001G016082F01LogDown)) + ((q11EdgeS001G016082F01LogK : Rat) * L2.hi))) = N3.frac (2994431456413) 1099511627776 := root129_rup_cert (2994431456413 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082F01LogPositive.lo = N3.frac (2994431456411) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G016082F01LogPositive.hi = N3.frac (2994431456413) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994431456411 : Int) * 1099511627776 = (2994431456411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogK : Rat) * L2.lo))) = q11EdgeS001G016082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994431456413 : Int) * 1099511627776 = (2994431456413 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082F01LogY * q11EdgeS001G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082F01LogY) * q11EdgeS001G016082F01LogP6) / ((1 : Rat) - (q11EdgeS001G016082F01LogY ^ 2))))) + ((q11EdgeS001G016082F01LogUp - q11EdgeS001G016082F01LogDown) / q11EdgeS001G016082F01LogDown)) + ((q11EdgeS001G016082F01LogK : Rat) * L2.hi))) = q11EdgeS001G016082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082F01LogValue : QI := ⟨((2994431456411 : Rat) / 1099511627776), ((2994431456413 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F01LogValue_exact : logI q11EdgeS001G016082F01LogArgument = q11EdgeS001G016082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082F01LogArgument q11EdgeS001G016082F01LogK q11EdgeS001G016082F01LogPositive q11EdgeS001G016082F01LogValue q11EdgeS001G016082F01LogK_exact q11EdgeS001G016082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01LogArgument = N3.frac (93320657678324192150026673137105698299561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (93320657678324192150026673137105698299561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93320657678324192150026673137105698299560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F01LogPositive.lo = N3.frac (2994431456411) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082F01LogPositive.hi = N3.frac (2994431456413) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082F01LogValue.lo = N3.frac (2994431456411) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082F01LogValue.hi = N3.frac (2994431456413) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994431456411 : Int) * 1099511627776 = (2994431456411 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082F01LogPositive.lo = q11EdgeS001G016082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2994431456413 : Int) * 1099511627776 = (2994431456413 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082F01LogPositive.hi = q11EdgeS001G016082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082F01AtanMagnitude : Rat := ((16072935819206626399 : Rat) / 408302706250000000)
def q11EdgeS001G016082F01AtanReduced : Rat := ((408302706250000000 : Rat) / 16072935819206626399)
def q11EdgeS001G016082F01AtanRatio : Rat := ((408302706250000000 : Rat) / 16072935819206626399)
def q11EdgeS001G016082F01AtanDown : Rat := ((27931025061 : Rat) / 1099511627776)
def q11EdgeS001G016082F01AtanUp : Rat := ((13965512531 : Rat) / 549755813888)
def q11EdgeS001G016082F01AtanIndex : Nat := 0
theorem q11EdgeS001G016082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082F01AtanArgument = q11EdgeS001G016082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082F01AtanArgument = N3.frac (16072935819206626399) (408302706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408302706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408302706249999999 rfl
  have hInt5 : (0 : Int) * 408302706250000000 ≤ (16072935819206626399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16072935819206626399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082F01AtanMagnitude = N3.frac (16072935819206626399) (408302706250000000) := rfl
  have hInt8 : (408302706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408302706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (16072935819206626399 : Int) * 408302706250000000 = (16072935819206626399 : Int) * 408302706250000000 := rfl
  have hBridge11 : q11EdgeS001G016082F01AtanArgument = q11EdgeS001G016082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082F01AtanMagnitude = q11EdgeS001G016082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G016082F01AtanMagnitude = N3.frac (16072935819206626399) (408302706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408302706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408302706249999999 rfl
  have hInt5 : (1 : Int) * 408302706250000000 < (16072935819206626399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15664633112956626398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408302706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408302706250000000 * (16072935819206626399 : Int) = (408302706250000000 : Int) * 1 * (16072935819206626399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082F01AtanMagnitude) = N3.frac (408302706250000000) (16072935819206626399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082F01AtanReduced = N3.frac (408302706250000000) (16072935819206626399) := rfl
  have hInt14 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408302706250000000 : Int) * 16072935819206626399 = (408302706250000000 : Int) * 16072935819206626399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082F01AtanMagnitude) = q11EdgeS001G016082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082F01AtanIndex_exact : atIdx q11EdgeS001G016082F01AtanReduced = q11EdgeS001G016082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G016082F01AtanReduced = N3.frac (408302706250000000) (16072935819206626399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (16072935819206626399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16072935819206626398 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408302706250000000 : Int) * 8 < (1 : Int) * 16072935819206626399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12806514169206626398 rfl
  have hBridge13 : q11EdgeS001G016082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082F01AtanIndex]
theorem q11EdgeS001G016082F01AtanRatio_exact : (q11EdgeS001G016082F01AtanReduced - (q11EdgeS001G016082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082F01AtanReduced * ((q11EdgeS001G016082F01AtanIndex : Rat) / 4)) = q11EdgeS001G016082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G016082F01AtanReduced = N3.frac (408302706250000000) (16072935819206626399) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408302706250000000 : Int) * 1 - (0 : Int) * 16072935819206626399) * (16072935819206626399 : Int) = (408302706250000000 : Int) * 16072935819206626399 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082F01AtanReduced - ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (408302706250000000) (16072935819206626399) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408302706250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 16072935819206626399 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082F01AtanReduced * ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082F01AtanReduced * ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408302706250000000 : Int) * 1 * (16072935819206626399 : Int) = (408302706250000000 : Int) * 16072935819206626399 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F01AtanReduced - ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F01AtanReduced * ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408302706250000000) (16072935819206626399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082F01AtanRatio = N3.frac (408302706250000000) (16072935819206626399) := rfl
  have hInt35 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16072935819206626399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408302706250000000 : Int) * 16072935819206626399 = (408302706250000000 : Int) * 16072935819206626399 := rfl
  have hBridge38 : ((q11EdgeS001G016082F01AtanReduced - ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F01AtanReduced * ((q11EdgeS001G016082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082F01AtanDown_exact : rdn q11EdgeS001G016082F01AtanRatio = q11EdgeS001G016082F01AtanDown := by
  have hBridge1 : q11EdgeS001G016082F01AtanRatio = N3.frac (408302706250000000) (16072935819206626399) := rfl
  have hInt2 : 0 < (16072935819206626399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27931025061 : Int) * 16072935819206626399 ≤ (408302706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4178621712266814661 rfl
  have hInt4 : (408302706250000000 : Int) * 1099511627776 < ((27931025061 : Int)+1) * 16072935819206626399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11894314106939811737 rfl
  have hBridge5 : (rdn q11EdgeS001G016082F01AtanRatio) = N3.frac (27931025061) 1099511627776 := root129_rdn_cert (27931025061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27931025061 : Int) * 1099511627776 = (27931025061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082F01AtanRatio) = q11EdgeS001G016082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082F01AtanUp_exact : rup q11EdgeS001G016082F01AtanRatio = q11EdgeS001G016082F01AtanUp := by
  have hBridge1 : q11EdgeS001G016082F01AtanRatio = N3.frac (408302706250000000) (16072935819206626399) := rfl
  have hInt2 : 0 < (16072935819206626399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27931025062 : Int)-1) * 16072935819206626399 < (408302706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4178621712266814660 rfl
  have hInt4 : (408302706250000000 : Int) * 1099511627776 ≤ (27931025062 : Int) * 16072935819206626399 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11894314106939811738 rfl
  have hBridge5 : (rup q11EdgeS001G016082F01AtanRatio) = N3.frac (27931025062) 1099511627776 := root129_rup_cert (27931025062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F01AtanUp = N3.frac (13965512531) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27931025062 : Int) * 549755813888 = (13965512531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082F01AtanRatio) = q11EdgeS001G016082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082F01AtanH0 : Rat := ((993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G016082F01AtanH1 : Rat := ((822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G016082F01AtanH2 : Rat := ((135984545598783023197439477126039559219876801740815673688132169343816883077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G016082F01AtanH3 : Rat := ((16068453235647567946773769896671406717166089923735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G016082F01AtanH4 : Rat := ((13291162736312297031284447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F01AtanP1 : Rat := ((780142160958210053721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082F01AtanP2 : Rat := ((608621791304545723005400461772001705945841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082F01AtanP3 : Rat := ((474811519474585037505894815824312400447941202264627949726524361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082F01AtanP4 : Rat := ((370420484850754007846621560832687527925431603218831944181860598848690755212425197281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082F01AtanP5 : Rat := ((288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082F01AtanP6 : Rat := ((225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082F01AtanH6_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 6 0 = q11EdgeS001G016082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082F01AtanH5_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 5 1 = q11EdgeS001G016082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-780142160958210053721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH6)) = q11EdgeS001G016082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F01AtanDown ^ 2) 5 0 q11EdgeS001G016082F01AtanH6 q11EdgeS001G016082F01AtanH5 q11EdgeS001G016082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_285cef19503261d8 : q11EdgeS001G016082F01AtanH4 = N3.frac (13291162736312297031284447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanH4_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 4 2 = q11EdgeS001G016082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH4 = N3.frac (13291162736312297031284447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_285cef19503261d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-780142160958210053721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-780142160958210053721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH5) = N3.frac (-780142160958210053721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-780142160958210053721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291162736312297031284447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH5)) = N3.frac (13291162736312297031284447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291162736312297031284447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291162736312297031284447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH5)) = q11EdgeS001G016082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F01AtanDown ^ 2) 4 1 q11EdgeS001G016082F01AtanH5 q11EdgeS001G016082F01AtanH4 q11EdgeS001G016082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c07da945a7d96398 : q11EdgeS001G016082F01AtanH3 = N3.frac (16068453235647567946773769896671406717166089923735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanH3_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 3 3 = q11EdgeS001G016082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH3 = N3.frac (16068453235647567946773769896671406717166089923735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c07da945a7d96398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F01AtanH4 = N3.frac (13291162736312297031284447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_285cef19503261d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-780142160958210053721 : Int) * (13291162736312297031284447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1152110713194879066680466172529499864166864143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH4) = N3.frac (-1152110713194879066680466172529499864166864143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1152110713194879066680466172529499864166864143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068453235647567946773769896671406717166089923735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH4)) = N3.frac (16068453235647567946773769896671406717166089923735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068453235647567946773769896671406717166089923735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068453235647567946773769896671406717166089923735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH4)) = q11EdgeS001G016082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F01AtanDown ^ 2) 3 2 q11EdgeS001G016082F01AtanH4 q11EdgeS001G016082F01AtanH3 q11EdgeS001G016082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_191dcd60d19ee07d : q11EdgeS001G016082F01AtanH2 = N3.frac (135984545598783023197439477126039559219876801740815673688132169343816883077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanH2_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 2 4 = q11EdgeS001G016082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH2 = N3.frac (135984545598783023197439477126039559219876801740815673688132169343816883077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_191dcd60d19ee07d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F01AtanH3 = N3.frac (16068453235647567946773769896671406717166089923735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c07da945a7d96398
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-780142160958210053721 : Int) * (16068453235647567946773769896671406717166089923735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12535677830514036094886086233033299767891663721397217446301631142967935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH3) = N3.frac (-12535677830514036094886086233033299767891663721397217446301631142967935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12535677830514036094886086233033299767891663721397217446301631142967935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135984545598783023197439477126039559219876801740815673688132169343816883077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH3)) = N3.frac (135984545598783023197439477126039559219876801740815673688132169343816883077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135984545598783023197439477126039559219876801740815673688132169343816883077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135984545598783023197439477126039559219876801740815673688132169343816883077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH3)) = q11EdgeS001G016082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F01AtanDown ^ 2) 2 3 q11EdgeS001G016082F01AtanH3 q11EdgeS001G016082F01AtanH2 q11EdgeS001G016082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44e2ed6f2f24dfd5 : q11EdgeS001G016082F01AtanH1 = N3.frac (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanH1_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 1 5 = q11EdgeS001G016082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH1 = N3.frac (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44e2ed6f2f24dfd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F01AtanH2 = N3.frac (135984545598783023197439477126039559219876801740815673688132169343816883077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_191dcd60d19ee07d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-780142160958210053721 : Int) * (135984545598783023197439477126039559219876801740815673688132169343816883077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-106087277260354839832016194924620364541831119772021010879983249960435017995245271172398945779517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH2) = N3.frac (-106087277260354839832016194924620364541831119772021010879983249960435017995245271172398945779517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-106087277260354839832016194924620364541831119772021010879983249960435017995245271172398945779517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH2)) = N3.frac (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH2)) = q11EdgeS001G016082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F01AtanDown ^ 2) 1 4 q11EdgeS001G016082F01AtanH2 q11EdgeS001G016082F01AtanH1 q11EdgeS001G016082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06f574dbac800b95 : q11EdgeS001G016082F01AtanH0 = N3.frac (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanH0_exact : hsum (-q11EdgeS001G016082F01AtanDown ^ 2) 0 6 = q11EdgeS001G016082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge8 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (-780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F01AtanH0 = N3.frac (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06f574dbac800b95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F01AtanH1 = N3.frac (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44e2ed6f2f24dfd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-780142160958210053721 : Int) * (822036746997769317202587308290503703028415747747995253396971069261673289371560875945323206633243209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-213768508063299048601840081060732046828607714926381278897996421319625353733515106248850204530058217120446466280116143563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH1) = N3.frac (-213768508063299048601840081060732046828607714926381278897996421319625353733515106248850204530058217120446466280116143563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-213768508063299048601840081060732046828607714926381278897996421319625353733515106248850204530058217120446466280116143563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH1)) = N3.frac (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F01AtanDown ^ 2)) * q11EdgeS001G016082F01AtanH1)) = q11EdgeS001G016082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F01AtanDown ^ 2) 0 5 q11EdgeS001G016082F01AtanH1 q11EdgeS001G016082F01AtanH0 q11EdgeS001G016082F01AtanH1_exact hBridge33
theorem q11EdgeS001G016082F01AtanP0_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_76c236eb5e3637df : q11EdgeS001G016082F01AtanP1 = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanP1_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP1 = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76c236eb5e3637df
  have hBridge2 : q11EdgeS001G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge10 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (780142160958210053721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01AtanP0 * (q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (780142160958210053721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (780142160958210053721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F01AtanP0 * (q11EdgeS001G016082F01AtanDown ^ 2)) = q11EdgeS001G016082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01AtanDown ^ 2) 0 q11EdgeS001G016082F01AtanP0 q11EdgeS001G016082F01AtanP1 q11EdgeS001G016082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_058cb4e669689a20 : q11EdgeS001G016082F01AtanP2 = N3.frac (608621791304545723005400461772001705945841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanP2_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP2 = N3.frac (608621791304545723005400461772001705945841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_058cb4e669689a20
  have hBridge2 : q11EdgeS001G016082F01AtanP1 = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76c236eb5e3637df
  have hBridge3 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge10 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (780142160958210053721 : Int) * (780142160958210053721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (608621791304545723005400461772001705945841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01AtanP1 * (q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (608621791304545723005400461772001705945841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608621791304545723005400461772001705945841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (608621791304545723005400461772001705945841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F01AtanP1 * (q11EdgeS001G016082F01AtanDown ^ 2)) = q11EdgeS001G016082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01AtanDown ^ 2) 1 q11EdgeS001G016082F01AtanP1 q11EdgeS001G016082F01AtanP2 q11EdgeS001G016082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5ff23903130c267 : q11EdgeS001G016082F01AtanP3 = N3.frac (474811519474585037505894815824312400447941202264627949726524361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanP3_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP3 = N3.frac (474811519474585037505894815824312400447941202264627949726524361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5ff23903130c267
  have hBridge2 : q11EdgeS001G016082F01AtanP2 = N3.frac (608621791304545723005400461772001705945841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_058cb4e669689a20
  have hBridge3 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge10 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608621791304545723005400461772001705945841 : Int) * (780142160958210053721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (474811519474585037505894815824312400447941202264627949726524361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01AtanP2 * (q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (474811519474585037505894815824312400447941202264627949726524361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474811519474585037505894815824312400447941202264627949726524361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (474811519474585037505894815824312400447941202264627949726524361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F01AtanP2 * (q11EdgeS001G016082F01AtanDown ^ 2)) = q11EdgeS001G016082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01AtanDown ^ 2) 2 q11EdgeS001G016082F01AtanP2 q11EdgeS001G016082F01AtanP3 q11EdgeS001G016082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3656f2113b3e26f9 : q11EdgeS001G016082F01AtanP4 = N3.frac (370420484850754007846621560832687527925431603218831944181860598848690755212425197281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanP4_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP4 = N3.frac (370420484850754007846621560832687527925431603218831944181860598848690755212425197281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3656f2113b3e26f9
  have hBridge2 : q11EdgeS001G016082F01AtanP3 = N3.frac (474811519474585037505894815824312400447941202264627949726524361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5ff23903130c267
  have hBridge3 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge10 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474811519474585037505894815824312400447941202264627949726524361 : Int) * (780142160958210053721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (370420484850754007846621560832687527925431603218831944181860598848690755212425197281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01AtanP3 * (q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (370420484850754007846621560832687527925431603218831944181860598848690755212425197281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370420484850754007846621560832687527925431603218831944181860598848690755212425197281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (370420484850754007846621560832687527925431603218831944181860598848690755212425197281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F01AtanP3 * (q11EdgeS001G016082F01AtanDown ^ 2)) = q11EdgeS001G016082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01AtanDown ^ 2) 3 q11EdgeS001G016082F01AtanP3 q11EdgeS001G016082F01AtanP4 q11EdgeS001G016082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e60b63ed098169b1 : q11EdgeS001G016082F01AtanP5 = N3.frac (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanP5_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP5 = N3.frac (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e60b63ed098169b1
  have hBridge2 : q11EdgeS001G016082F01AtanP4 = N3.frac (370420484850754007846621560832687527925431603218831944181860598848690755212425197281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3656f2113b3e26f9
  have hBridge3 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge10 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370420484850754007846621560832687527925431603218831944181860598848690755212425197281 : Int) * (780142160958210053721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01AtanP4 * (q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F01AtanP4 * (q11EdgeS001G016082F01AtanDown ^ 2)) = q11EdgeS001G016082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01AtanDown ^ 2) 4 q11EdgeS001G016082F01AtanP4 q11EdgeS001G016082F01AtanP5 q11EdgeS001G016082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f325b8c4b133d657 : q11EdgeS001G016082F01AtanP6 = N3.frac (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanP6_exact : (q11EdgeS001G016082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G016082F01AtanP6 = N3.frac (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f325b8c4b133d657
  have hBridge2 : q11EdgeS001G016082F01AtanP5 = N3.frac (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e60b63ed098169b1
  have hBridge3 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27931025061 : Int) * (27931025061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (780142160958210053721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F01AtanDown ^ 2) = (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanDown) := pow_two q11EdgeS001G016082F01AtanDown
  have hBridge10 : (q11EdgeS001G016082F01AtanDown ^ 2) = N3.frac (780142160958210053721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288980637514655141998320157696651547974652915493637009813464274158082636759989851547839476013321033132601 : Int) * (780142160958210053721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F01AtanP5 * (q11EdgeS001G016082F01AtanDown ^ 2)) = N3.frac (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F01AtanP5 * (q11EdgeS001G016082F01AtanDown ^ 2)) = q11EdgeS001G016082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F01AtanDown ^ 2) 5 q11EdgeS001G016082F01AtanP5 q11EdgeS001G016082F01AtanP6 q11EdgeS001G016082F01AtanP5_exact hBridge19
def q11EdgeS001G016082F01AtanSeries : QI := ⟨((436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Rat) / (5005 * 2 ^ 520)), ((436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G016082F01AtanShifted : QI := ⟨((436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Rat) / (5005 * 2 ^ 520)), ((436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G016082F01AtanPositive : QI := ⟨((506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423 : Rat) / (95462799072265625 * 2 ^ 520)), ((506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G016082F01AtanValue : QI := ⟨((1699183806927 : Rat) / 1099511627776), ((1699183806929 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7c4d5cd4a2aadeed : q11EdgeS001G016082F01AtanSeries.lo = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7da88082c75a3ca : q11EdgeS001G016082F01AtanSeries.hi = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanSeries_exact : atser q11EdgeS001G016082F01AtanRatio = q11EdgeS001G016082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082F01AtanRatio q11EdgeS001G016082F01AtanDown q11EdgeS001G016082F01AtanUp q11EdgeS001G016082F01AtanH0 q11EdgeS001G016082F01AtanP6 q11EdgeS001G016082F01AtanSeries
    q11EdgeS001G016082F01AtanDown_exact q11EdgeS001G016082F01AtanUp_exact q11EdgeS001G016082F01AtanH0_exact q11EdgeS001G016082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01AtanDown = N3.frac (27931025061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082F01AtanUp = N3.frac (13965512531) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082F01AtanH0 = N3.frac (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06f574dbac800b95
  have hBridge7 : q11EdgeS001G016082F01AtanP6 = N3.frac (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f325b8c4b133d657
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27931025061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27931025061 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27931025061 : Int) * (993952434555396507968927041140098839570108122524324671160905855846829709122750344826164610808323006885702274743227668806197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27762110359008742256871987395364678700049708436706570972295845423119453982906880206585995432998581372707425798437799357454496359103017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanH0) = N3.frac (27762110359008742256871987395364678700049708436706570972295845423119453982906880206585995432998581372707425798437799357454496359103017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27931025061 : Int) * (225445979025764246330922735736005605002555022150113421993304408331552176030564519780758037185370538873707748627768825126458321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) = N3.frac (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) / (13 : Rat)) = N3.frac (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27762110359008742256871987395364678700049708436706570972295845423119453982906880206585995432998581372707425798437799357454496359103017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanH0) - ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) / (13 : Rat))) = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27762110359008742256871987395364678700049708436706570972295845423119453982906880206585995432998581372707425798437799357454496359103017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6296937290070301528946780231097052833362831292706228093687454003310361025738781103973782962201754423852605840912099415121633858022982581 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436310316259953599610830901319008318214350422950457392234622866874404568197292886550243020060508269685260913391541614068142818199984676496875482861889420022581 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanH0) + ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) / (13 : Rat))) = N3.frac (436310316259953599610830901319008318214350422950457392234622866874404568197292886550243020060508269685260913391541614068142818199984676496875482861889420022581) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13965512531 : Int) * 1099511627776 - (27931025061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082F01AtanUp - q11EdgeS001G016082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((436310316259953599610830901319008318214350422950457392234622866874404568197292886550243020060508269685260913391541614068142818199984676496875482861889420022581 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanH0) + ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F01AtanUp - q11EdgeS001G016082F01AtanDown)) = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082F01AtanSeries.lo = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4d5cd4a2aadeed
  have hBridge52 : q11EdgeS001G016082F01AtanSeries.hi = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7da88082c75a3ca
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanH0) - ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) / (13 : Rat))) = q11EdgeS001G016082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanH0) + ((q11EdgeS001G016082F01AtanDown * q11EdgeS001G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F01AtanUp - q11EdgeS001G016082F01AtanDown)) = q11EdgeS001G016082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1c49aea2f3827bb : q11EdgeS001G016082F01AtanShifted.lo = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6e70c046f5658e9 : q11EdgeS001G016082F01AtanShifted.hi = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanShifted_exact : atanS q11EdgeS001G016082F01AtanReduced = q11EdgeS001G016082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082F01AtanReduced q11EdgeS001G016082F01AtanRatio q11EdgeS001G016082F01AtanIndex q11EdgeS001G016082F01AtanSeries q11EdgeS001G016082F01AtanShifted
    q11EdgeS001G016082F01AtanIndex_exact q11EdgeS001G016082F01AtanRatio_exact q11EdgeS001G016082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01AtanSeries.lo = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4d5cd4a2aadeed
  have hBridge5 : q11EdgeS001G016082F01AtanSeries.hi = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7da88082c75a3ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082F01AtanSeries.lo) = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082F01AtanSeries.hi) = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082F01AtanShifted.lo = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c49aea2f3827bb
  have hBridge17 : q11EdgeS001G016082F01AtanShifted.hi = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6e70c046f5658e9
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082F01AtanSeries.lo) = q11EdgeS001G016082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082F01AtanSeries.hi) = q11EdgeS001G016082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_364d85522653e2e0 : q11EdgeS001G016082F01AtanPositive.lo = N3.frac (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_730282968638a688 : q11EdgeS001G016082F01AtanPositive.hi = N3.frac (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F01AtanPositive_exact : atanP q11EdgeS001G016082F01AtanMagnitude = q11EdgeS001G016082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082F01AtanMagnitude q11EdgeS001G016082F01AtanReduced q11EdgeS001G016082F01AtanShifted q11EdgeS001G016082F01AtanPositive
    q11EdgeS001G016082F01AtanReduced_exact q11EdgeS001G016082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01AtanMagnitude = N3.frac (16072935819206626399) (408302706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408302706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408302706249999999 rfl
  have hInt7 : (1 : Int) * 408302706250000000 < (16072935819206626399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15664633112956626398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082F01AtanShifted.lo = N3.frac (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c49aea2f3827bb
  have hBridge24 : q11EdgeS001G016082F01AtanShifted.hi = N3.frac (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6e70c046f5658e9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (436310316275577951105162442437073212349465220310729125938661047484454648780217872103035946989210401731093690707196547858405458347576393615150320729847402353461 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F01AtanShifted.hi) = N3.frac (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (436310316259953599605982259605654186037061402172512661552933486779020772565153546967694042070689408235201100510646263161776311702482359947231824791211723435211 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F01AtanShifted.lo) = N3.frac (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082F01AtanPositive.lo = N3.frac (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_364d85522653e2e0
  have hBridge46 : q11EdgeS001G016082F01AtanPositive.hi = N3.frac (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_730282968638a688
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F01AtanShifted.hi) = q11EdgeS001G016082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F01AtanShifted.lo) = q11EdgeS001G016082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082F01AtanValue_exact : atanI q11EdgeS001G016082F01AtanArgument = q11EdgeS001G016082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082F01AtanArgument q11EdgeS001G016082F01AtanMagnitude q11EdgeS001G016082F01AtanPositive q11EdgeS001G016082F01AtanValue
    q11EdgeS001G016082F01AtanMagnitude_exact q11EdgeS001G016082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01AtanArgument = N3.frac (16072935819206626399) (408302706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408302706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408302706249999999 rfl
  have hInt7 : (0 : Int) * 408302706250000000 ≤ (16072935819206626399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16072935819206626399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F01AtanPositive.lo = N3.frac (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_364d85522653e2e0
  have hBridge10 : q11EdgeS001G016082F01AtanPositive.hi = N3.frac (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_730282968638a688
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699183806927 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16952085220225207538905749137488407619126894139008581106937991275313149802507860010760421016823131253264619239843393380225865266089907032286188521825662968901416527748661248 rfl
  have hInt13 : (506375218446820023279162287261522550821489084964790929349664991129494921814901174655341873972682268734285764013100685824325044363172007400088076191995101113893380550661187423 : Int) * 1099511627776 < ((1699183806927 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 310714314630178593649414539514954267517758974669902204320339474671109843217600062933054915224999874877539137841325369727796782114153220812351997089870874631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G016082F01AtanPositive.lo) = N3.frac (1699183806927) 1099511627776 := root129_rdn_cert (1699183806927 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699183806929 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16952087123273677538442030853488271121677508816097775732968588944178483918505170204670213569725388997216987882555044340387413240605464863284833653266374847319828135344603135 rfl
  have hInt17 : (506375218447118034135506051825155578477493320268416463350382371079035574760421815012710362551493612210544540061767196116679295590386437978398241307608697713929140143270451361 : Int) * 1099511627776 ≤ (1699183806929 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310714312727130123649878257798954404015208359992813009694308877002244509101602752739145122672097617133586769198613718767635234139637662981353351958430162752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G016082F01AtanPositive.hi) = N3.frac (1699183806929) 1099511627776 := root129_rup_cert (1699183806929 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082F01AtanValue.lo = N3.frac (1699183806927) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082F01AtanValue.hi = N3.frac (1699183806929) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699183806927 : Int) * 1099511627776 = (1699183806927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082F01AtanPositive.lo) = q11EdgeS001G016082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699183806929 : Int) * 1099511627776 = (1699183806929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082F01AtanPositive.hi) = q11EdgeS001G016082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082F01 : EV := ⟨⟨((1720094046193 : Rat) / 1099511627776), ((1720094046199 : Rat) / 1099511627776)⟩, ⟨((2994431456411 : Rat) / 2199023255552), ((2994431456413 : Rat) / 2199023255552)⟩, ⟨((1699183806927 : Rat) / 1099511627776), ((1699183806929 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082F01AtU_exact : edge q11EdgeS001G016082F01U q11EdgeS001G016082Y = q11EdgeS001G016082F01 := by
  refine q11Edge082_exact q11EdgeS001G016082F01U q11EdgeS001G016082Y q11EdgeS001G016082F01LogArgument q11EdgeS001G016082F01AtanArgument q11EdgeS001G016082F01LogValue q11EdgeS001G016082F01AtanValue q11EdgeS001G016082F01
    q11EdgeS001G016082F01LogArgument_exact q11EdgeS001G016082F01AtanArgument_exact q11EdgeS001G016082F01LogValue_exact q11EdgeS001G016082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F01U = N3.frac (305385780564925901581) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (305385780564925901581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305385780564925901581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082F01LogValue.lo = N3.frac (2994431456411) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082F01LogValue.hi = N3.frac (2994431456413) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994431456411 : Int) * (2199023255552 : Int) = (2994431456411 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) = N3.frac (2994431456411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2994431456413 : Int) * (2199023255552 : Int) = (2994431456413 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) = N3.frac (2994431456413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082F01AtanValue.lo = N3.frac (1699183806927) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082F01AtanValue.hi = N3.frac (1699183806929) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994431456411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795408200859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) - (1 : Rat)) = N3.frac (795408200859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305385780564925901581 : Int) * (795408200859 : Int) * (172121720120779408653355581440000 : Int) = (242906354287069080015191713658079 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) - (1 : Rat))) = N3.frac (242906354287069080015191713658079) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1699183806927 : Int) * (1075760750754871304083472384 : Int) = (164773069861312004096015625 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.lo) = N3.frac (164773069861312004096015625) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((242906354287069080015191713658079 : Int) * 1075760750754871304083472384 + (164773069861312004096015625 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (269270045464879000670554213658079 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.lo)) = N3.frac (269270045464879000670554213658079) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2994431456413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795408200861 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) - (1 : Rat)) = N3.frac (795408200861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305385780564925901581 : Int) * (795408200861 : Int) * (172121720120779408653355581440000 : Int) = (242906354287679851576321565461241 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) - (1 : Rat))) = N3.frac (242906354287679851576321565461241) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1699183806929 : Int) * (1075760750754871304083472384 : Int) = (164773069861505947881484375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.hi) = N3.frac (164773069861505947881484375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((242906354287679851576321565461241 : Int) * 1075760750754871304083472384 + (164773069861505947881484375 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (269270045465520803237359065461241 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.hi)) = N3.frac (269270045465520803237359065461241) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1720094046193 : Int) * 172121720120779408653355581440000 ≤ (269270045464879000670554213658079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156082978813019545340399325282304 rfl
  have hInt80 : (269270045464879000670554213658079 : Int) * 1099511627776 < ((1720094046193 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16038741307759863312956256157695 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.lo))) = N3.frac (1720094046193) 1099511627776 := root129_rdn_cert (1720094046193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1720094046199 : Int)-1) * 172121720120779408653355581440000 < (269270045465520803237359065461241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143763147540091502720781910015 rfl
  have hInt84 : (269270045465520803237359065461241 : Int) * 1099511627776 ≤ (1720094046199 : Int) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170977956973239317150634799529984 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.hi))) = N3.frac (1720094046199) 1099511627776 := root129_rup_cert (1720094046199 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082F01.g.lo = N3.frac (1720094046193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1720094046193 : Int) * 1099511627776 = (1720094046193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.lo))) = q11EdgeS001G016082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082F01.g.hi = N3.frac (1720094046199) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1720094046199 : Int) * 1099511627776 = (1720094046199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F01AtanValue.hi))) = q11EdgeS001G016082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082F01.l.lo = N3.frac (2994431456411) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994431456411 : Int) * 2199023255552 = (2994431456411 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.lo) = q11EdgeS001G016082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082F01.l.hi = N3.frac (2994431456413) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2994431456413 : Int) * 2199023255552 = (2994431456413 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F01LogValue.hi) = q11EdgeS001G016082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082F01.a.lo = N3.frac (1699183806927) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699183806927 : Int) * 1099511627776 = (1699183806927 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082F01AtanValue.lo = q11EdgeS001G016082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082F01.a.hi = N3.frac (1699183806929) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699183806929 : Int) * 1099511627776 = (1699183806929 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082F01AtanValue.hi = q11EdgeS001G016082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082F01_exact : edge (q11EdgeS001G016082X + frequencyEdge 1) q11EdgeS001G016082Y = q11EdgeS001G016082F01 := by
  rw [q11EdgeS001G016082F01U_exact]
  exact q11EdgeS001G016082F01AtU_exact

end Li2Lean.P0.Q11Data
end
