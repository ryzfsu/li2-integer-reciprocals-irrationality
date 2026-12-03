/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G021.Coordinates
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
def q11EdgeS004G021082P07U : Rat := ((168917283499504512083 : Rat) / 180796319401266850625)
def q11EdgeS004G021082P07LogArgument : Rat := ((48646072660505649829507209194275892998889 : Rat) / 32687309109044900220460784160506062890625)
def q11EdgeS004G021082P07AtanArgument : Rat := ((168917283499504512083 : Rat) / 141820393440625000000)
theorem q11EdgeS004G021082P07U_exact : q11EdgeS004G021082X - pinnedEdge 7 = q11EdgeS004G021082P07U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (36 : Int) * 1446370555210134805000) * (180796319401266850625 : Int) = (168917283499504512083 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 7) = N3.frac (168917283499504512083) (180796319401266850625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P07U = N3.frac (168917283499504512083) (180796319401266850625) := rfl
  have hInt9 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168917283499504512083 : Int) * 180796319401266850625 = (168917283499504512083 : Int) * 180796319401266850625 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 7) = q11EdgeS004G021082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P07LogArgument_exact : q11EdgeS004G021082P07U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P07LogArgument := by
  have hBridge1 : q11EdgeS004G021082P07U = N3.frac (168917283499504512083) (180796319401266850625) := rfl
  have hInt2 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168917283499504512083 : Int) * (168917283499504512083 : Int) * (32687309109044900220460784160506062890625 : Int) = (28533048664851979304106818569275892998889 : Int) * 180796319401266850625 * 180796319401266850625 := rfl
  have hBridge6 : (q11EdgeS004G021082P07U * q11EdgeS004G021082P07U) = N3.frac (28533048664851979304106818569275892998889) (32687309109044900220460784160506062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07U ^ 2) = (q11EdgeS004G021082P07U * q11EdgeS004G021082P07U) := pow_two q11EdgeS004G021082P07U
  have hBridge8 : (q11EdgeS004G021082P07U ^ 2) = N3.frac (28533048664851979304106818569275892998889) (32687309109044900220460784160506062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt10 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226912629505000000 : Int) * (226912629505000000 : Int) * (83679511319154944564379607450895521 : Int) = (51489341428873396545025000000000000 : Int) * 289274111042026961 * 289274111042026961 := rfl
  have hBridge14 : (q11EdgeS004G021082Y * q11EdgeS004G021082Y) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G021082Y ^ 2) = (q11EdgeS004G021082Y * q11EdgeS004G021082Y) := pow_two q11EdgeS004G021082Y
  have hBridge16 : (q11EdgeS004G021082Y ^ 2) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := hBridge15.trans hBridge14
  have hInt17 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((28533048664851979304106818569275892998889 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 32687309109044900220460784160506062890625) * (32687309109044900220460784160506062890625 : Int) = (48646072660505649829507209194275892998889 : Int) * 32687309109044900220460784160506062890625 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P07U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (48646072660505649829507209194275892998889) (32687309109044900220460784160506062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P07LogArgument = N3.frac (48646072660505649829507209194275892998889) (32687309109044900220460784160506062890625) := rfl
  have hInt23 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48646072660505649829507209194275892998889 : Int) * 32687309109044900220460784160506062890625 = (48646072660505649829507209194275892998889 : Int) * 32687309109044900220460784160506062890625 := rfl
  have hBridge26 : ((q11EdgeS004G021082P07U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P07AtanArgument_exact : q11EdgeS004G021082P07U / q11EdgeS004G021082Y = q11EdgeS004G021082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P07U = N3.frac (168917283499504512083) (180796319401266850625) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141820393440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168917283499504512083 : Int) * 289274111042026961 * (141820393440625000000 : Int) = (168917283499504512083 : Int) * 180796319401266850625 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P07U / q11EdgeS004G021082Y) = N3.frac (168917283499504512083) (141820393440625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P07AtanArgument = N3.frac (168917283499504512083) (141820393440625000000) := rfl
  have hInt10 : (141820393440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141820393440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168917283499504512083 : Int) * 141820393440625000000 = (168917283499504512083 : Int) * 141820393440625000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P07U / q11EdgeS004G021082Y) = q11EdgeS004G021082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P07LogK : Int := 1
def q11EdgeS004G021082P07LogDown : Rat := ((409080190399 : Rat) / 549755813888)
def q11EdgeS004G021082P07LogUp : Rat := ((818160380799 : Rat) / 1099511627776)
def q11EdgeS004G021082P07LogY : Rat := ((-140675623489 : Rat) / 958836004287)
theorem q11EdgeS004G021082P07LogK_exact : logRed q11EdgeS004G021082P07LogArgument = q11EdgeS004G021082P07LogK := by
  have hBridge1 : q11EdgeS004G021082P07LogArgument = N3.frac (48646072660505649829507209194275892998889) (32687309109044900220460784160506062890625) := rfl
  have hInt2 : (32687309109044900220460784160506062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8965011245315962646607333933476954394366 : Int) * 48646072660505649829507209194275892998889 + (13341954426013425297318338548891838672815 : Int) * 32687309109044900220460784160506062890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P07LogArgument.num = (48646072660505649829507209194275892998889 : Int) ∧ q11EdgeS004G021082P07LogArgument.den = (32687309109044900220460784160506062890625 : Nat) := N3.canonical hInt2 (-8965011245315962646607333933476954394366) (13341954426013425297318338548891838672815) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 48646072660505649829507209194275892998889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (48646072660505649829507209194275892998889 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 48646072660505649829507209194275892998889 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 32687309109044900220460784160506062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (32687309109044900220460784160506062890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 32687309109044900220460784160506062890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65374618218089800440921568321012125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48646072660505649829507209194275892998889 : Int) * 1 * (65374618218089800440921568321012125781250 : Int) = (48646072660505649829507209194275892998889 : Int) * 32687309109044900220460784160506062890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P07LogArgument / pow2z (1 : Int)) = N3.frac (48646072660505649829507209194275892998889) (65374618218089800440921568321012125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (65374618218089800440921568321012125781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65374618218089800440921568321012125781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (48646072660505649829507209194275892998889 : Int) * 3 ≤ (4 : Int) * 65374618218089800440921568321012125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115560254890842252275164645701220824128333 rfl
  have hBridge42 : (q11EdgeS004G021082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (65374618218089800440921568321012125781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65374618218089800440921568321012125781249 rfl
  have hInt45 : (2 : Int) * 65374618218089800440921568321012125781250 ≤ (48646072660505649829507209194275892998889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15188981545337348606678490940803427434167 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 48646072660505649829507209194275892998889 : Int) - (Nat.log2 32687309109044900220460784160506062890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G021082P07LogDown_exact : rdn (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK) = q11EdgeS004G021082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogArgument = N3.frac (48646072660505649829507209194275892998889) (32687309109044900220460784160506062890625) := rfl
  have hInt10 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (65374618218089800440921568321012125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48646072660505649829507209194275892998889 : Int) * 1 * (65374618218089800440921568321012125781250 : Int) = (48646072660505649829507209194275892998889 : Int) * 32687309109044900220460784160506062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK) = N3.frac (48646072660505649829507209194275892998889) (65374618218089800440921568321012125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (65374618218089800440921568321012125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818160380798 : Int) * 65374618218089800440921568321012125781250 ≤ (48646072660505649829507209194275892998889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25918730381909817554586198881473301103364 rfl
  have hInt18 : (48646072660505649829507209194275892998889 : Int) * 1099511627776 < ((818160380798 : Int)+1) * 65374618218089800440921568321012125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39455887836179982886335369439538824677885 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK)) = N3.frac (818160380798) 1099511627776 := root129_rdn_cert (818160380798 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P07LogDown = N3.frac (409080190399) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818160380798 : Int) * 549755813888 = (409080190399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK)) = q11EdgeS004G021082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P07LogUp_exact : rup (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK) = q11EdgeS004G021082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogArgument = N3.frac (48646072660505649829507209194275892998889) (32687309109044900220460784160506062890625) := rfl
  have hInt10 : (32687309109044900220460784160506062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (65374618218089800440921568321012125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48646072660505649829507209194275892998889 : Int) * 1 * (65374618218089800440921568321012125781250 : Int) = (48646072660505649829507209194275892998889 : Int) * 32687309109044900220460784160506062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK) = N3.frac (48646072660505649829507209194275892998889) (65374618218089800440921568321012125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (65374618218089800440921568321012125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818160380799 : Int)-1) * 65374618218089800440921568321012125781250 < (48646072660505649829507209194275892998889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25918730381909817554586198881473301103363 rfl
  have hInt18 : (48646072660505649829507209194275892998889 : Int) * 1099511627776 ≤ (818160380799 : Int) * 65374618218089800440921568321012125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39455887836179982886335369439538824677886 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK)) = N3.frac (818160380799) 1099511627776 := root129_rup_cert (818160380799 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P07LogUp = N3.frac (818160380799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818160380799 : Int) * 1099511627776 = (818160380799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P07LogArgument / pow2z q11EdgeS004G021082P07LogK)) = q11EdgeS004G021082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P07LogY_exact : logCoordinate q11EdgeS004G021082P07LogDown = q11EdgeS004G021082P07LogY := by
  have hBridge1 : q11EdgeS004G021082P07LogDown = N3.frac (409080190399) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409080190399 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140675623489 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P07LogDown - (1 : Rat)) = N3.frac (-140675623489) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409080190399 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958836004287 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P07LogDown + (1 : Rat)) = N3.frac (958836004287) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140675623489 : Int) * 549755813888 * (958836004287 : Int) = (-140675623489 : Int) * 549755813888 * (958836004287 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P07LogDown - (1 : Rat)) / (q11EdgeS004G021082P07LogDown + (1 : Rat))) = N3.frac (-140675623489) (958836004287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P07LogDown = ((q11EdgeS004G021082P07LogDown - (1 : Rat)) / (q11EdgeS004G021082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P07LogDown = N3.frac (-140675623489) (958836004287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt23 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140675623489 : Int) * 958836004287 = (-140675623489 : Int) * 958836004287 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P07LogDown = q11EdgeS004G021082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P07LogH0 : Rat := ((1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332 : Rat) / 1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285)
def q11EdgeS004G021082P07LogH1 : Rat := ((491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207 : Rat) / 1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765)
def q11EdgeS004G021082P07LogH2 : Rat := ((321538884111259658198854508702671807009559655793104182305619630611692512 : Rat) / 1582941721339875026714494791469071774003098233251670143549301670844257685)
def q11EdgeS004G021082P07LogH3 : Rat := ((50031653771340798658790381970672847844952097795 : Rat) / 344354890113679358930659940682363238385513707473)
def q11EdgeS004G021082P07LogH4 : Rat := ((127051086341775662999508 : Rat) / 1123670146031962078462451)
def q11EdgeS004G021082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P07LogP1 : Rat := ((19789631044018888533121 : Rat) / 919366483117059882378369)
def q11EdgeS004G021082P07LogP2 : Rat := ((391629496858396124138854284393331463114000641 : Rat) / 845234730279031153738892581674891585128079100161)
def q11EdgeS004G021082P07LogP3 : Rat := ((7750203248782413717030118893660411805776524190902059394906343730561 : Rat) / 777080481385029558568933806721180689056066405414456252287839002050817409)
def q11EdgeS004G021082P07LogP4 : Rat := ((153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881 : Rat) / 714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921)
def q11EdgeS004G021082P07LogP5 : Rat := ((3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601 : Rat) / 656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849)
def q11EdgeS004G021082P07LogP6 : Rat := ((60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721 : Rat) / 603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281)
theorem q11EdgeS004G021082P07LogH6_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 6 0 = q11EdgeS004G021082P07LogH6 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P07LogH5_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 5 1 = q11EdgeS004G021082P07LogH5 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789631044018888533121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919366483117059882378369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH6)) = q11EdgeS004G021082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 5 0 q11EdgeS004G021082P07LogH6 q11EdgeS004G021082P07LogH5 q11EdgeS004G021082P07LogH6_exact hBridge32
theorem q11EdgeS004G021082P07LogH4_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 4 2 = q11EdgeS004G021082P07LogH4 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH4 = N3.frac (127051086341775662999508) (1123670146031962078462451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10113031314287658706162059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789631044018888533121 : Int) * (1 : Int) * (10113031314287658706162059 : Int) = (19789631044018888533121 : Int) * 919366483117059882378369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH5) = N3.frac (19789631044018888533121) (10113031314287658706162059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10113031314287658706162059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1123670146031962078462451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10113031314287658706162059 + (19789631044018888533121 : Int) * 9) * (1123670146031962078462451 : Int) = (127051086341775662999508 : Int) * 9 * 10113031314287658706162059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH5)) = N3.frac (127051086341775662999508) (1123670146031962078462451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1123670146031962078462451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1123670146031962078462451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127051086341775662999508 : Int) * 1123670146031962078462451 = (127051086341775662999508 : Int) * 1123670146031962078462451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH5)) = q11EdgeS004G021082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 4 1 q11EdgeS004G021082P07LogH5 q11EdgeS004G021082P07LogH4 q11EdgeS004G021082P07LogH5_exact hBridge32
theorem q11EdgeS004G021082P07LogH3_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 3 3 = q11EdgeS004G021082P07LogH3 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH3 = N3.frac (50031653771340798658790381970672847844952097795) (344354890113679358930659940682363238385513707473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P07LogH4 = N3.frac (127051086341775662999508) (1123670146031962078462451) := rfl
  have hInt19 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1123670146031962078462451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344354890113679358930659940682363238385513707473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789631044018888533121 : Int) * (127051086341775662999508 : Int) * (344354890113679358930659940682363238385513707473 : Int) = (838098040815175954410390444620956647021568156 : Int) * 919366483117059882378369 * 1123670146031962078462451 := rfl
  have hBridge23 : ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH4) = N3.frac (838098040815175954410390444620956647021568156) (344354890113679358930659940682363238385513707473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344354890113679358930659940682363238385513707473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344354890113679358930659940682363238385513707473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 344354890113679358930659940682363238385513707473 + (838098040815175954410390444620956647021568156 : Int) * 7) * (344354890113679358930659940682363238385513707473 : Int) = (50031653771340798658790381970672847844952097795 : Int) * 7 * 344354890113679358930659940682363238385513707473 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH4)) = N3.frac (50031653771340798658790381970672847844952097795) (344354890113679358930659940682363238385513707473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344354890113679358930659940682363238385513707473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344354890113679358930659940682363238385513707473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50031653771340798658790381970672847844952097795 : Int) * 344354890113679358930659940682363238385513707473 = (50031653771340798658790381970672847844952097795 : Int) * 344354890113679358930659940682363238385513707473 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH4)) = q11EdgeS004G021082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 3 2 q11EdgeS004G021082P07LogH4 q11EdgeS004G021082P07LogH3 q11EdgeS004G021082P07LogH4_exact hBridge32
theorem q11EdgeS004G021082P07LogH2_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 2 4 = q11EdgeS004G021082P07LogH2 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH2 = N3.frac (321538884111259658198854508702671807009559655793104182305619630611692512) (1582941721339875026714494791469071774003098233251670143549301670844257685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P07LogH3 = N3.frac (50031653771340798658790381970672847844952097795) (344354890113679358930659940682363238385513707473) := rfl
  have hInt19 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344354890113679358930659940682363238385513707473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316588344267975005342898958293814354800619646650334028709860334168851537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789631044018888533121 : Int) * (50031653771340798658790381970672847844952097795 : Int) * (316588344267975005342898958293814354800619646650334028709860334168851537 : Int) = (990107968656930571191110081771490441788001828554030719151859288568195 : Int) * 919366483117059882378369 * 344354890113679358930659940682363238385513707473 := rfl
  have hBridge23 : ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH3) = N3.frac (990107968656930571191110081771490441788001828554030719151859288568195) (316588344267975005342898958293814354800619646650334028709860334168851537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316588344267975005342898958293814354800619646650334028709860334168851537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1582941721339875026714494791469071774003098233251670143549301670844257685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316588344267975005342898958293814354800619646650334028709860334168851537 + (990107968656930571191110081771490441788001828554030719151859288568195 : Int) * 5) * (1582941721339875026714494791469071774003098233251670143549301670844257685 : Int) = (321538884111259658198854508702671807009559655793104182305619630611692512 : Int) * 5 * 316588344267975005342898958293814354800619646650334028709860334168851537 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH3)) = N3.frac (321538884111259658198854508702671807009559655793104182305619630611692512) (1582941721339875026714494791469071774003098233251670143549301670844257685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1582941721339875026714494791469071774003098233251670143549301670844257685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1582941721339875026714494791469071774003098233251670143549301670844257685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321538884111259658198854508702671807009559655793104182305619630611692512 : Int) * 1582941721339875026714494791469071774003098233251670143549301670844257685 = (321538884111259658198854508702671807009559655793104182305619630611692512 : Int) * 1582941721339875026714494791469071774003098233251670143549301670844257685 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH3)) = q11EdgeS004G021082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 2 3 q11EdgeS004G021082P07LogH3 q11EdgeS004G021082P07LogH2 q11EdgeS004G021082P07LogH3_exact hBridge32
theorem q11EdgeS004G021082P07LogH1_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 1 5 = q11EdgeS004G021082P07LogH1 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH1 = N3.frac (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207) (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P07LogH2 = N3.frac (321538884111259658198854508702671807009559655793104182305619630611692512) (1582941721339875026714494791469071774003098233251670143549301670844257685) := rfl
  have hInt19 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1582941721339875026714494791469071774003098233251670143549301670844257685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789631044018888533121 : Int) * (321538884111259658198854508702671807009559655793104182305619630611692512 : Int) * (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) = (6363135882867375879699105219364682360331849168221061954803599145479846163394779267502779689952 : Int) * 919366483117059882378369 * 1582941721339875026714494791469071774003098233251670143549301670844257685 := rfl
  have hBridge23 : ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH2) = N3.frac (6363135882867375879699105219364682360331849168221061954803599145479846163394779267502779689952) (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 + (6363135882867375879699105219364682360331849168221061954803599145479846163394779267502779689952 : Int) * 3) * (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) = (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207 : Int) * 3 * 1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH2)) = N3.frac (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207) (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207 : Int) * 1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 = (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207 : Int) * 1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH2)) = q11EdgeS004G021082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 1 4 q11EdgeS004G021082P07LogH2 q11EdgeS004G021082P07LogH1 q11EdgeS004G021082P07LogH2_exact hBridge32
theorem q11EdgeS004G021082P07LogH0_exact : hsum (q11EdgeS004G021082P07LogY ^ 2) 0 6 = q11EdgeS004G021082P07LogH0 := by
  have hBridge1 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt2 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge6 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge8 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P07LogH0 = N3.frac (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332) (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P07LogH1 = N3.frac (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207) (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765) := rfl
  have hInt19 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19789631044018888533121 : Int) * (491464323658702683440330721965475249727571876526819794830688223463517954136797853893957481695207 : Int) * (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) = (9725897636504009325132090846570955963291447671929472897991783349078301985733058340384328328999687927920873668646451047 : Int) * 919366483117059882378369 * 1455303563327505922681894850238331702101720082075796198627653872954114323920209223879364106015765 := rfl
  have hBridge23 : ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH1) = N3.frac (9725897636504009325132090846570955963291447671929472897991783349078301985733058340384328328999687927920873668646451047) (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 + (9725897636504009325132090846570955963291447671929472897991783349078301985733058340384328328999687927920873668646451047 : Int) * 1) * (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) = (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332 : Int) * 1 * 1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH1)) = N3.frac (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332) (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332 : Int) * 1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 = (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332 : Int) * 1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P07LogY ^ 2) * q11EdgeS004G021082P07LogH1)) = q11EdgeS004G021082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 0 5 q11EdgeS004G021082P07LogH1 q11EdgeS004G021082P07LogH0 q11EdgeS004G021082P07LogH1_exact hBridge32
theorem q11EdgeS004G021082P07LogP0_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P07LogP0 := by
  have hBridge1 : q11EdgeS004G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P07LogP1_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P07LogP1 := by
  have hBridge1 : q11EdgeS004G021082P07LogP1 = N3.frac (19789631044018888533121) (919366483117059882378369) := rfl
  have hBridge2 : q11EdgeS004G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt4 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge8 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge10 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19789631044018888533121 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 1 * 919366483117059882378369 := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogP0 * (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19789631044018888533121 : Int) * 919366483117059882378369 = (19789631044018888533121 : Int) * 919366483117059882378369 := rfl
  have hBridge19 : (q11EdgeS004G021082P07LogP0 * (q11EdgeS004G021082P07LogY ^ 2)) = q11EdgeS004G021082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 0 q11EdgeS004G021082P07LogP0 q11EdgeS004G021082P07LogP1 q11EdgeS004G021082P07LogP0_exact hBridge19
theorem q11EdgeS004G021082P07LogP2_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P07LogP2 := by
  have hBridge1 : q11EdgeS004G021082P07LogP2 = N3.frac (391629496858396124138854284393331463114000641) (845234730279031153738892581674891585128079100161) := rfl
  have hBridge2 : q11EdgeS004G021082P07LogP1 = N3.frac (19789631044018888533121) (919366483117059882378369) := rfl
  have hBridge3 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt4 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge8 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge10 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge9.trans hBridge8
  have hInt11 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845234730279031153738892581674891585128079100161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19789631044018888533121 : Int) * (19789631044018888533121 : Int) * (845234730279031153738892581674891585128079100161 : Int) = (391629496858396124138854284393331463114000641 : Int) * 919366483117059882378369 * 919366483117059882378369 := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogP1 * (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (391629496858396124138854284393331463114000641) (845234730279031153738892581674891585128079100161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845234730279031153738892581674891585128079100161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845234730279031153738892581674891585128079100161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391629496858396124138854284393331463114000641 : Int) * 845234730279031153738892581674891585128079100161 = (391629496858396124138854284393331463114000641 : Int) * 845234730279031153738892581674891585128079100161 := rfl
  have hBridge19 : (q11EdgeS004G021082P07LogP1 * (q11EdgeS004G021082P07LogY ^ 2)) = q11EdgeS004G021082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 1 q11EdgeS004G021082P07LogP1 q11EdgeS004G021082P07LogP2 q11EdgeS004G021082P07LogP1_exact hBridge19
theorem q11EdgeS004G021082P07LogP3_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P07LogP3 := by
  have hBridge1 : q11EdgeS004G021082P07LogP3 = N3.frac (7750203248782413717030118893660411805776524190902059394906343730561) (777080481385029558568933806721180689056066405414456252287839002050817409) := rfl
  have hBridge2 : q11EdgeS004G021082P07LogP2 = N3.frac (391629496858396124138854284393331463114000641) (845234730279031153738892581674891585128079100161) := rfl
  have hBridge3 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt4 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge8 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge10 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge9.trans hBridge8
  have hInt11 : (845234730279031153738892581674891585128079100161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777080481385029558568933806721180689056066405414456252287839002050817409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391629496858396124138854284393331463114000641 : Int) * (19789631044018888533121 : Int) * (777080481385029558568933806721180689056066405414456252287839002050817409 : Int) = (7750203248782413717030118893660411805776524190902059394906343730561 : Int) * 845234730279031153738892581674891585128079100161 * 919366483117059882378369 := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogP2 * (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (7750203248782413717030118893660411805776524190902059394906343730561) (777080481385029558568933806721180689056066405414456252287839002050817409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777080481385029558568933806721180689056066405414456252287839002050817409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777080481385029558568933806721180689056066405414456252287839002050817409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7750203248782413717030118893660411805776524190902059394906343730561 : Int) * 777080481385029558568933806721180689056066405414456252287839002050817409 = (7750203248782413717030118893660411805776524190902059394906343730561 : Int) * 777080481385029558568933806721180689056066405414456252287839002050817409 := rfl
  have hBridge19 : (q11EdgeS004G021082P07LogP2 * (q11EdgeS004G021082P07LogY ^ 2)) = q11EdgeS004G021082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 2 q11EdgeS004G021082P07LogP2 q11EdgeS004G021082P07LogP3 q11EdgeS004G021082P07LogP2_exact hBridge19
theorem q11EdgeS004G021082P07LogP4_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P07LogP4 := by
  have hBridge1 : q11EdgeS004G021082P07LogP4 = N3.frac (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881) (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921) := rfl
  have hBridge2 : q11EdgeS004G021082P07LogP3 = N3.frac (7750203248782413717030118893660411805776524190902059394906343730561) (777080481385029558568933806721180689056066405414456252287839002050817409) := rfl
  have hBridge3 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt4 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge8 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge10 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge9.trans hBridge8
  have hInt11 : (777080481385029558568933806721180689056066405414456252287839002050817409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7750203248782413717030118893660411805776524190902059394906343730561 : Int) * (19789631044018888533121 : Int) * (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 : Int) = (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881 : Int) * 777080481385029558568933806721180689056066405414456252287839002050817409 * 919366483117059882378369 := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogP3 * (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881) (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881 : Int) * 714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 = (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881 : Int) * 714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 := rfl
  have hBridge19 : (q11EdgeS004G021082P07LogP3 * (q11EdgeS004G021082P07LogY ^ 2)) = q11EdgeS004G021082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 3 q11EdgeS004G021082P07LogP3 q11EdgeS004G021082P07LogP4 q11EdgeS004G021082P07LogP3_exact hBridge19
theorem q11EdgeS004G021082P07LogP5_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P07LogP5 := by
  have hBridge1 : q11EdgeS004G021082P07LogP5 = N3.frac (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601) (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849) := rfl
  have hBridge2 : q11EdgeS004G021082P07LogP4 = N3.frac (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881) (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921) := rfl
  have hBridge3 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt4 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge8 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge10 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge9.trans hBridge8
  have hInt11 : (714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153373662809560499666549780765409468387896674220012286261274546638592534827931712148410881 : Int) * (19789631044018888533121 : Int) * (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 : Int) = (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601 : Int) * 714421749269866543862021108298817381031753494837209042962666446722928849924466346268051470225921 * 919366483117059882378369 := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogP4 * (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601) (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601 : Int) * 656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 = (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601 : Int) * 656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 := rfl
  have hBridge19 : (q11EdgeS004G021082P07LogP4 * (q11EdgeS004G021082P07LogY ^ 2)) = q11EdgeS004G021082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 4 q11EdgeS004G021082P07LogP4 q11EdgeS004G021082P07LogP5 q11EdgeS004G021082P07LogP4_exact hBridge19
theorem q11EdgeS004G021082P07LogP6_exact : (q11EdgeS004G021082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P07LogP6 := by
  have hBridge1 : q11EdgeS004G021082P07LogP6 = N3.frac (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721) (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281) := rfl
  have hBridge2 : q11EdgeS004G021082P07LogP5 = N3.frac (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601) (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849) := rfl
  have hBridge3 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hInt4 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge8 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge10 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge9.trans hBridge8
  have hInt11 : (656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3035208198870963727707172659219946231970439383483481415064063912076189693231345923355184640085831260993285289601 : Int) * (19789631044018888533121 : Int) * (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 : Int) = (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721 : Int) * 656815411088575148247870790238171998211931969960484871366717389292368585249777919066980260868763857651512192339233502849 * 919366483117059882378369 := rfl
  have hBridge15 : (q11EdgeS004G021082P07LogP5 * (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721) (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721 : Int) * 603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 = (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721 : Int) * 603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 := rfl
  have hBridge19 : (q11EdgeS004G021082P07LogP5 * (q11EdgeS004G021082P07LogY ^ 2)) = q11EdgeS004G021082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07LogY ^ 2) 5 q11EdgeS004G021082P07LogP5 q11EdgeS004G021082P07LogP6 q11EdgeS004G021082P07LogP5_exact hBridge19
def q11EdgeS004G021082P07LogPositive : QI := ⟨((437148425643 : Rat) / 1099511627776), ((437148425711 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P07LogPositive_exact : logPos q11EdgeS004G021082P07LogArgument q11EdgeS004G021082P07LogK = q11EdgeS004G021082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P07LogArgument q11EdgeS004G021082P07LogK q11EdgeS004G021082P07LogDown q11EdgeS004G021082P07LogUp q11EdgeS004G021082P07LogY q11EdgeS004G021082P07LogH0 q11EdgeS004G021082P07LogP6 q11EdgeS004G021082P07LogPositive
    q11EdgeS004G021082P07LogDown_exact q11EdgeS004G021082P07LogUp_exact q11EdgeS004G021082P07LogY_exact q11EdgeS004G021082P07LogH0_exact q11EdgeS004G021082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P07LogDown = N3.frac (409080190399) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G021082P07LogUp = N3.frac (818160380799) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P07LogY = N3.frac (-140675623489) (958836004287) := rfl
  have hBridge7 : q11EdgeS004G021082P07LogH0 = N3.frac (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332) (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285) := rfl
  have hBridge8 : q11EdgeS004G021082P07LogP6 = N3.frac (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721) (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409080190399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409080190398 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958836004287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958836004286 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140675623489 : Int) * 1 < (0 : Int) * 958836004287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140675623488 rfl
  have hBridge16 : q11EdgeS004G021082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082P07LogY) = N3.frac (140675623489) (958836004287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140675623489) (958836004287))
  have hInt18 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140675623489 : Int) * (1347683216520638570570794811702106507876486201295139396052416094870569864531576967550899674543148286847667932137455438332 : Int) * (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) = (-189586176749701816151468286750480186330209185769698893844840539470775990449713856838614733059244566485277904719067884237307890180348 : Int) * 958836004287 * 1337957318884134561245662720855535551913194753623209923154424311521491562545843909210515346214148598919747058468808987285 := rfl
  have hBridge22 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0) = N3.frac (-189586176749701816151468286750480186330209185769698893844840539470775990449713856838614733059244566485277904719067884237307890180348) (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-189586176749701816151468286750480186330209185769698893844840539470775990449713856838614733059244566485277904719067884237307890180348 : Int) * (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) = (-379172353499403632302936573500960372660418371539397787689681078941551980899427713677229466118489132970555809438135768474615780360696 : Int) * 1 * 1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) = N3.frac (-379172353499403632302936573500960372660418371539397787689681078941551980899427713677229466118489132970555809438135768474615780360696) (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (578997028013552395163959285967356572847483522577850649118431641182560485383092688167068061698493994006733845028292487509307972359246423798995842022303955647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140675623489 : Int) * (60065650397437480166625331951543067332375974114131337466136699002287875565943991899628685698783235879619716530692568837995230565374721 : Int) * (578997028013552395163959285967356572847483522577850649118431641182560485383092688167068061698493994006733845028292487509307972359246423798995842022303955647 : Int) = (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * 958836004287 * 603854074549589270292177269339900274069111972895852493350178760695618581572840223942678436829897433259664372889744774842592604584154045057473281 := rfl
  have hBridge32 : ((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) = N3.frac (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569) (578997028013552395163959285967356572847483522577850649118431641182560485383092688167068061698493994006733845028292487509307972359246423798995842022303955647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958836004287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140675623489 : Int) * (-140675623489 : Int) * (919366483117059882378369 : Int) = (19789631044018888533121 : Int) * 958836004287 * 958836004287 := rfl
  have hBridge37 : (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) = N3.frac (19789631044018888533121) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082P07LogY ^ 2) = (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogY) := pow_two q11EdgeS004G021082P07LogY
  have hBridge39 : (q11EdgeS004G021082P07LogY ^ 2) = N3.frac (19789631044018888533121) (919366483117059882378369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919366483117059882378369 - (19789631044018888533121 : Int) * 1) * (919366483117059882378369 : Int) = (899576852073040993845248 : Int) * 1 * 919366483117059882378369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2)) = N3.frac (899576852073040993845248) (919366483117059882378369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (578997028013552395163959285967356572847483522577850649118431641182560485383092688167068061698493994006733845028292487509307972359246423798995842022303955647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919366483117059882378369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (566533948523071618177259091129255829245508368617425763682497739800189568381409737191770146234598030632696062523076924427505335069765911450150169752501223424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899576852073040993845248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * 919366483117059882378369 * (566533948523071618177259091129255829245508368617425763682497739800189568381409737191770146234598030632696062523076924427505335069765911450150169752501223424 : Int) = (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * 578997028013552395163959285967356572847483522577850649118431641182560485383092688167068061698493994006733845028292487509307972359246423798995842022303955647 * (899576852073040993845248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))) = N3.frac (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569) (566533948523071618177259091129255829245508368617425763682497739800189568381409737191770146234598030632696062523076924427505335069765911450150169752501223424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (566533948523071618177259091129255829245508368617425763682497739800189568381409737191770146234598030632696062523076924427505335069765911450150169752501223424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * (283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 : Int) = (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * 1 * 566533948523071618177259091129255829245508368617425763682497739800189568381409737191770146234598030632696062523076924427505335069765911450150169752501223424 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2)))) = N3.frac (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569) (283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G021082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G021082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818160380799 : Int) * 549755813888 - (409080190399 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G021082P07LogUp - q11EdgeS004G021082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818160380798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409080190399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818160380798 : Int) = (1 : Int) * 1099511627776 * (409080190399 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082P07LogUp - q11EdgeS004G021082P07LogDown) / q11EdgeS004G021082P07LogDown) = N3.frac (1) (818160380798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-379172353499403632302936573500960372660418371539397787689681078941551980899427713677229466118489132970555809438135768474615780360696 : Int) * 283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 - (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * 1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795) * (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) = (-4604778074545355196092420992270300753478973823713704748893623770272458787676530740960757544327044697041233840214089471783019600722186293869710774085208416503 : Int) * 1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 * 283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) = N3.frac (-4604778074545355196092420992270300753478973823713704748893623770272458787676530740960757544327044697041233840214089471783019600722186293869710774085208416503) (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4604778074545355196092420992270300753478973823713704748893623770272458787676530740960757544327044697041233840214089471783019600722186293869710774085208416503 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160) * (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 : Int) = (590728347395591985589866932662065454539817229592770826651939971865201992146090413287473975618934645034840326276961676680373124885868186901467246715284901546388644690048697 : Int) * 15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogK : Rat) * L2.lo)) = N3.frac (590728347395591985589866932662065454539817229592770826651939971865201992146090413287473975618934645034840326276961676680373124885868186901467246715284901546388644690048697) (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-379172353499403632302936573500960372660418371539397787689681078941551980899427713677229466118489132970555809438135768474615780360696 : Int) * 283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 + (8449772819931818170337090181344914132617498154269150343682245556251171132704419795333830868265949356026458971172617126264031292592398851594421569 : Int) * 1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795) * (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) = (-4604778073615880185899920993533220833531033269125779951924017232467411776488901916363271366840323301531979411051178984954031716833142851684546900409822043913 : Int) * 1282881649545411072222831124674394370761920915836930018660396529725037907357841119165806531288068675213869634122954573788184388490795 * 283266974261535809088629545564627914622754184308712881841248869900094784190704868595885073117299015316348031261538462213752667534882955725075084876250611712 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) = N3.frac (-4604778073615880185899920993533220833531033269125779951924017232467411776488901916363271366840323301531979411051178984954031716833142851684546900409822043913) (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818160380798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4604778073615880185899920993533220833531033269125779951924017232467411776488901916363271366840323301531979411051178984954031716833142851684546900409822043913 : Int) * 818160380798 + (1 : Int) * 15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160) * (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) = (-4604778073596837851474989922404135323126527617065903904402383243567821252803763343373769985060932350870817516099981336458355487776186114269607440608850697993 : Int) * 15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 * 818160380798 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogUp - q11EdgeS004G021082P07LogDown) / q11EdgeS004G021082P07LogDown)) = N3.frac (-4604778073596837851474989922404135323126527617065903904402383243567821252803763343373769985060932350870817516099981336458355487776186114269607440608850697993) (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4604778073596837851474989922404135323126527617065903904402383243567821252803763343373769985060932350870817516099981336458355487776186114269607440608850697993 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160) * (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 : Int) = (590728347486049648614102729919541297955298876288275528246816452620208471731169233080363835047016263719913225440738034442429785982954596949175732336811265021699840985614663 : Int) * 15579683584384469499874625006054535304251480136979208501268687844505213130488767772773679021451445842399141719384615421756396714418562564879129668193783644160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogUp - q11EdgeS004G021082P07LogDown) / q11EdgeS004G021082P07LogDown)) + ((q11EdgeS004G021082P07LogK : Rat) * L2.hi)) = N3.frac (590728347486049648614102729919541297955298876288275528246816452620208471731169233080363835047016263719913225440738034442429785982954596949175732336811265021699840985614663) (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (437148425643 : Int) * 1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 ≤ (590728347395591985589866932662065454539817229592770826651939971865201992146090413287473975618934645034840326276961676680373124885868186901467246715284901546388644690048697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253589765657227155196768567571739755124576708377607879171210936409015726186622142680764329181851375359698134558024433811070861483969060503948176555790297477941827177807872 rfl
  have hInt115 : (590728347395591985589866932662065454539817229592770826651939971865201992146090413287473975618934645034840326276961676680373124885868186901467246715284901546388644690048697 : Int) * 1099511627776 < ((437148425643 : Int)+1) * 1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1232204643559126213550430014701222367244377009519731798760449510187627066561711575883620037945705028982871380611559403865587455549661555195736888541425702522058172822192127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogK : Rat) * L2.lo))) = N3.frac (437148425643) 1099511627776 := root129_rdn_cert (437148425643 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((437148425711 : Int)-1) * 1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 < (590728347486049648614102729919541297955298876288275528246816452620208471731169233080363835047016263719913225440738034442429785982954596949175732336811265021699840985614663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164616664751939830150844734037994393631983481699632114345472844451274843789559529720852697045012357194792956379359241876016302714876653077391785479564124573538315023679487 rfl
  have hInt119 : (590728347486049648614102729919541297955298876288275528246816452620208471731169233080363835047016263719913225440738034442429785982954596949175732336811265021699840985614663 : Int) * 1099511627776 ≤ (437148425711 : Int) * 1485794409216353368747198582272962122368953717897339677931660446596642792748333718564384367127556404342569515169583837676658317033630615699685065097216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1321177744464413538596353848234967728736970236197707563586187602145367948958774188843531670082544047147776558790224595800642014318753962622293279617651875426461684976320512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogUp - q11EdgeS004G021082P07LogDown) / q11EdgeS004G021082P07LogDown)) + ((q11EdgeS004G021082P07LogK : Rat) * L2.hi))) = N3.frac (437148425711) 1099511627776 := root129_rup_cert (437148425711 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082P07LogPositive.lo = N3.frac (437148425643) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G021082P07LogPositive.hi = N3.frac (437148425711) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (437148425643 : Int) * 1099511627776 = (437148425643 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogK : Rat) * L2.lo))) = q11EdgeS004G021082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (437148425711 : Int) * 1099511627776 = (437148425711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082P07LogY * q11EdgeS004G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P07LogY) * q11EdgeS004G021082P07LogP6) / ((1 : Rat) - (q11EdgeS004G021082P07LogY ^ 2))))) + ((q11EdgeS004G021082P07LogUp - q11EdgeS004G021082P07LogDown) / q11EdgeS004G021082P07LogDown)) + ((q11EdgeS004G021082P07LogK : Rat) * L2.hi))) = q11EdgeS004G021082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082P07LogValue : QI := ⟨((437148425643 : Rat) / 1099511627776), ((437148425711 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P07LogValue_exact : logI q11EdgeS004G021082P07LogArgument = q11EdgeS004G021082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P07LogArgument q11EdgeS004G021082P07LogK q11EdgeS004G021082P07LogPositive q11EdgeS004G021082P07LogValue q11EdgeS004G021082P07LogK_exact q11EdgeS004G021082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P07LogArgument = N3.frac (48646072660505649829507209194275892998889) (32687309109044900220460784160506062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32687309109044900220460784160506062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32687309109044900220460784160506062890624 rfl
  have hInt7 : (0 : Int) * 32687309109044900220460784160506062890625 < (48646072660505649829507209194275892998889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48646072660505649829507209194275892998888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P07LogPositive.lo = N3.frac (437148425643) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082P07LogPositive.hi = N3.frac (437148425711) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082P07LogValue.lo = N3.frac (437148425643) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082P07LogValue.hi = N3.frac (437148425711) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437148425643 : Int) * 1099511627776 = (437148425643 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082P07LogPositive.lo = q11EdgeS004G021082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (437148425711 : Int) * 1099511627776 = (437148425711 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082P07LogPositive.hi = q11EdgeS004G021082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P07AtanMagnitude : Rat := ((168917283499504512083 : Rat) / 141820393440625000000)
def q11EdgeS004G021082P07AtanReduced : Rat := ((141820393440625000000 : Rat) / 168917283499504512083)
def q11EdgeS004G021082P07AtanRatio : Rat := ((60529723263986463751 : Rat) / 1101130314319893048332)
def q11EdgeS004G021082P07AtanDown : Rat := ((60440743197 : Rat) / 1099511627776)
def q11EdgeS004G021082P07AtanUp : Rat := ((30220371599 : Rat) / 549755813888)
def q11EdgeS004G021082P07AtanIndex : Nat := 3
theorem q11EdgeS004G021082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P07AtanArgument = q11EdgeS004G021082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P07AtanArgument = N3.frac (168917283499504512083) (141820393440625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141820393440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141820393440624999999 rfl
  have hInt5 : (0 : Int) * 141820393440625000000 ≤ (168917283499504512083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168917283499504512083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P07AtanMagnitude = N3.frac (168917283499504512083) (141820393440625000000) := rfl
  have hInt8 : (141820393440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141820393440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168917283499504512083 : Int) * 141820393440625000000 = (168917283499504512083 : Int) * 141820393440625000000 := rfl
  have hBridge11 : q11EdgeS004G021082P07AtanArgument = q11EdgeS004G021082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P07AtanMagnitude = q11EdgeS004G021082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P07AtanMagnitude = N3.frac (168917283499504512083) (141820393440625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141820393440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141820393440624999999 rfl
  have hInt5 : (1 : Int) * 141820393440625000000 < (168917283499504512083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27096890058879512082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141820393440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141820393440625000000 * (168917283499504512083 : Int) = (141820393440625000000 : Int) * 1 * (168917283499504512083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P07AtanMagnitude) = N3.frac (141820393440625000000) (168917283499504512083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P07AtanReduced = N3.frac (141820393440625000000) (168917283499504512083) := rfl
  have hInt14 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141820393440625000000 : Int) * 168917283499504512083 = (141820393440625000000 : Int) * 168917283499504512083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P07AtanMagnitude) = q11EdgeS004G021082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P07AtanIndex_exact : atIdx q11EdgeS004G021082P07AtanReduced = q11EdgeS004G021082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P07AtanReduced = N3.frac (141820393440625000000) (168917283499504512083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (168917283499504512083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168917283499504512082 rfl
  have hInt12 : (1 : Int) * 168917283499504512083 ≤ (141820393440625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965645864025495487917 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (168917283499504512083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168917283499504512082 rfl
  have hInt24 : (3 : Int) * 168917283499504512083 ≤ (141820393440625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627811297026486463751 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (168917283499504512083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168917283499504512082 rfl
  have hInt36 : (5 : Int) * 168917283499504512083 ≤ (141820393440625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289976730027477439585 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G021082P07AtanIndex]
theorem q11EdgeS004G021082P07AtanRatio_exact : (q11EdgeS004G021082P07AtanReduced - (q11EdgeS004G021082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P07AtanReduced * ((q11EdgeS004G021082P07AtanIndex : Rat) / 4)) = q11EdgeS004G021082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P07AtanReduced = N3.frac (141820393440625000000) (168917283499504512083) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G021082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G021082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (675669133998018048332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141820393440625000000 : Int) * 4 - (3 : Int) * 168917283499504512083) * (675669133998018048332 : Int) = (60529723263986463751 : Int) * 168917283499504512083 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082P07AtanReduced - ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (60529723263986463751) (675669133998018048332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141820393440625000000 : Int) * (3 : Int) * (168917283499504512083 : Int) = (106365295080468750000 : Int) * 168917283499504512083 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082P07AtanReduced * ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (106365295080468750000) (168917283499504512083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 168917283499504512083 + (106365295080468750000 : Int) * 1) * (168917283499504512083 : Int) = (275282578579973262083 : Int) * 1 * 168917283499504512083 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P07AtanReduced * ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (275282578579973262083) (168917283499504512083) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (675669133998018048332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (168917283499504512083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1101130314319893048332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275282578579973262083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60529723263986463751 : Int) * 168917283499504512083 * (1101130314319893048332 : Int) = (60529723263986463751 : Int) * 675669133998018048332 * (275282578579973262083 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P07AtanReduced - ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P07AtanReduced * ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60529723263986463751) (1101130314319893048332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P07AtanRatio = N3.frac (60529723263986463751) (1101130314319893048332) := rfl
  have hInt35 : (1101130314319893048332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1101130314319893048332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60529723263986463751 : Int) * 1101130314319893048332 = (60529723263986463751 : Int) * 1101130314319893048332 := rfl
  have hBridge38 : ((q11EdgeS004G021082P07AtanReduced - ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P07AtanReduced * ((q11EdgeS004G021082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P07AtanDown_exact : rdn q11EdgeS004G021082P07AtanRatio = q11EdgeS004G021082P07AtanDown := by
  have hBridge1 : q11EdgeS004G021082P07AtanRatio = N3.frac (60529723263986463751) (1101130314319893048332) := rfl
  have hInt2 : 0 < (1101130314319893048332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60440743197 : Int) * 1101130314319893048332 ≤ (60529723263986463751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576025074952107550372 rfl
  have hInt4 : (60529723263986463751 : Int) * 1099511627776 < ((60440743197 : Int)+1) * 1101130314319893048332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525105239367785497959 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P07AtanRatio) = N3.frac (60440743197) 1099511627776 := root129_rdn_cert (60440743197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60440743197 : Int) * 1099511627776 = (60440743197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P07AtanRatio) = q11EdgeS004G021082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P07AtanUp_exact : rup q11EdgeS004G021082P07AtanRatio = q11EdgeS004G021082P07AtanUp := by
  have hBridge1 : q11EdgeS004G021082P07AtanRatio = N3.frac (60529723263986463751) (1101130314319893048332) := rfl
  have hInt2 : 0 < (1101130314319893048332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60440743198 : Int)-1) * 1101130314319893048332 < (60529723263986463751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576025074952107550371 rfl
  have hInt4 : (60529723263986463751 : Int) * 1099511627776 ≤ (60440743198 : Int) * 1101130314319893048332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525105239367785497960 rfl
  have hBridge5 : (rup q11EdgeS004G021082P07AtanRatio) = N3.frac (60440743198) 1099511627776 := root129_rup_cert (60440743198 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P07AtanUp = N3.frac (30220371599) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60440743198 : Int) * 549755813888 = (30220371599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P07AtanRatio) = q11EdgeS004G021082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P07AtanH0 : Rat := ((993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G021082P07AtanH1 : Rat := ((820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G021082P07AtanH2 : Rat := ((135754268112999101130809597477393951662012526138355194587903052064587591957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G021082P07AtanH3 : Rat := ((16038827466825364652086475579540218154899661236151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G021082P07AtanH4 : Rat := ((13265306264817069605740655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P07AtanP1 : Rat := ((3653083438205701780809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P07AtanP2 : Rat := ((13345018606492791381323241505311993880694481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P07AtanP3 : Rat := ((48750466453925749553785882864488951628825415453511043427358015129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P07AtanP4 : Rat := ((178089521607638803541513040922746480762354903964445300830326811148858612044034863859361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P07AtanP5 : Rat := ((650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P07AtanP6 : Rat := ((2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P07AtanH6_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 6 0 = q11EdgeS004G021082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P07AtanH5_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 5 1 = q11EdgeS004G021082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3653083438205701780809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH6)) = q11EdgeS004G021082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P07AtanDown ^ 2) 5 0 q11EdgeS004G021082P07AtanH6 q11EdgeS004G021082P07AtanH5 q11EdgeS004G021082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2075a4bf99c34145 : q11EdgeS004G021082P07AtanH4 = N3.frac (13265306264817069605740655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanH4_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 4 2 = q11EdgeS004G021082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH4 = N3.frac (13265306264817069605740655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2075a4bf99c34145
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3653083438205701780809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3653083438205701780809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH5) = N3.frac (-3653083438205701780809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3653083438205701780809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265306264817069605740655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH5)) = N3.frac (13265306264817069605740655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265306264817069605740655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265306264817069605740655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH5)) = q11EdgeS004G021082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P07AtanDown ^ 2) 4 1 q11EdgeS004G021082P07AtanH5 q11EdgeS004G021082P07AtanH4 q11EdgeS004G021082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c4fa0958ce514ce : q11EdgeS004G021082P07AtanH3 = N3.frac (16038827466825364652086475579540218154899661236151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanH3_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 3 3 = q11EdgeS004G021082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH3 = N3.frac (16038827466825364652086475579540218154899661236151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c4fa0958ce514ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P07AtanH4 = N3.frac (13265306264817069605740655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2075a4bf99c34145
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3653083438205701780809 : Int) * (13265306264817069605740655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5384363402081064022008225762699294473656676655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH4) = N3.frac (-5384363402081064022008225762699294473656676655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5384363402081064022008225762699294473656676655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16038827466825364652086475579540218154899661236151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH4)) = N3.frac (16038827466825364652086475579540218154899661236151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16038827466825364652086475579540218154899661236151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16038827466825364652086475579540218154899661236151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH4)) = q11EdgeS004G021082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P07AtanDown ^ 2) 3 2 q11EdgeS004G021082P07AtanH4 q11EdgeS004G021082P07AtanH3 q11EdgeS004G021082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e202ee9416faed8 : q11EdgeS004G021082P07AtanH2 = N3.frac (135754268112999101130809597477393951662012526138355194587903052064587591957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanH2_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 2 4 = q11EdgeS004G021082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH2 = N3.frac (135754268112999101130809597477393951662012526138355194587903052064587591957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e202ee9416faed8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P07AtanH3 = N3.frac (16038827466825364652086475579540218154899661236151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c4fa0958ce514ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3653083438205701780809 : Int) * (16038827466825364652086475579540218154899661236151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-58591174987298449420862015962154811340746784213493037492125086988826159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH3) = N3.frac (-58591174987298449420862015962154811340746784213493037492125086988826159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-58591174987298449420862015962154811340746784213493037492125086988826159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135754268112999101130809597477393951662012526138355194587903052064587591957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH3)) = N3.frac (135754268112999101130809597477393951662012526138355194587903052064587591957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135754268112999101130809597477393951662012526138355194587903052064587591957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135754268112999101130809597477393951662012526138355194587903052064587591957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH3)) = q11EdgeS004G021082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P07AtanDown ^ 2) 2 3 q11EdgeS004G021082P07AtanH3 q11EdgeS004G021082P07AtanH2 q11EdgeS004G021082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f4be87c110f6eeb7 : q11EdgeS004G021082P07AtanH1 = N3.frac (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanH1_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 1 5 = q11EdgeS004G021082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH1 = N3.frac (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4be87c110f6eeb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P07AtanH2 = N3.frac (135754268112999101130809597477393951662012526138355194587903052064587591957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e202ee9416faed8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3653083438205701780809 : Int) * (135754268112999101130809597477393951662012526138355194587903052064587591957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-495921668509333423553113971220538244074878942961889099813860198091704015177150619917719945353213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH2) = N3.frac (-495921668509333423553113971220538244074878942961889099813860198091704015177150619917719945353213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-495921668509333423553113971220538244074878942961889099813860198091704015177150619917719945353213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH2)) = N3.frac (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH2)) = q11EdgeS004G021082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P07AtanDown ^ 2) 1 4 q11EdgeS004G021082P07AtanH2 q11EdgeS004G021082P07AtanH1 q11EdgeS004G021082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0112632063227252 : q11EdgeS004G021082P07AtanH0 = N3.frac (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanH0_exact : hsum (-q11EdgeS004G021082P07AtanDown ^ 2) 0 6 = q11EdgeS004G021082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge8 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (-3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P07AtanH0 = N3.frac (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0112632063227252
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P07AtanH1 = N3.frac (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4be87c110f6eeb7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3653083438205701780809 : Int) * (820867243824022381451424014961615949389816604278425649130169438417279482380015159899087243634522121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-999565511126365934027964160483258146813046101172246390660603495366967421809996016926301405700667605339669482613134591963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH1) = N3.frac (-999565511126365934027964160483258146813046101172246390660603495366967421809996016926301405700667605339669482613134591963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-999565511126365934027964160483258146813046101172246390660603495366967421809996016926301405700667605339669482613134591963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH1)) = N3.frac (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P07AtanDown ^ 2)) * q11EdgeS004G021082P07AtanH1)) = q11EdgeS004G021082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P07AtanDown ^ 2) 0 5 q11EdgeS004G021082P07AtanH1 q11EdgeS004G021082P07AtanH0 q11EdgeS004G021082P07AtanH1_exact hBridge33
theorem q11EdgeS004G021082P07AtanP0_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4c20abfd75dfc6d : q11EdgeS004G021082P07AtanP1 = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanP1_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP1 = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4c20abfd75dfc6d
  have hBridge2 : q11EdgeS004G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge10 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3653083438205701780809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07AtanP0 * (q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3653083438205701780809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3653083438205701780809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P07AtanP0 * (q11EdgeS004G021082P07AtanDown ^ 2)) = q11EdgeS004G021082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07AtanDown ^ 2) 0 q11EdgeS004G021082P07AtanP0 q11EdgeS004G021082P07AtanP1 q11EdgeS004G021082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36a207b2e6867387 : q11EdgeS004G021082P07AtanP2 = N3.frac (13345018606492791381323241505311993880694481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanP2_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP2 = N3.frac (13345018606492791381323241505311993880694481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36a207b2e6867387
  have hBridge2 : q11EdgeS004G021082P07AtanP1 = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4c20abfd75dfc6d
  have hBridge3 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge10 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3653083438205701780809 : Int) * (3653083438205701780809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13345018606492791381323241505311993880694481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07AtanP1 * (q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (13345018606492791381323241505311993880694481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13345018606492791381323241505311993880694481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13345018606492791381323241505311993880694481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P07AtanP1 * (q11EdgeS004G021082P07AtanDown ^ 2)) = q11EdgeS004G021082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07AtanDown ^ 2) 1 q11EdgeS004G021082P07AtanP1 q11EdgeS004G021082P07AtanP2 q11EdgeS004G021082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a8c2cfb20d92004 : q11EdgeS004G021082P07AtanP3 = N3.frac (48750466453925749553785882864488951628825415453511043427358015129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanP3_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP3 = N3.frac (48750466453925749553785882864488951628825415453511043427358015129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a8c2cfb20d92004
  have hBridge2 : q11EdgeS004G021082P07AtanP2 = N3.frac (13345018606492791381323241505311993880694481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36a207b2e6867387
  have hBridge3 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge10 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13345018606492791381323241505311993880694481 : Int) * (3653083438205701780809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48750466453925749553785882864488951628825415453511043427358015129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07AtanP2 * (q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (48750466453925749553785882864488951628825415453511043427358015129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48750466453925749553785882864488951628825415453511043427358015129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48750466453925749553785882864488951628825415453511043427358015129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P07AtanP2 * (q11EdgeS004G021082P07AtanDown ^ 2)) = q11EdgeS004G021082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07AtanDown ^ 2) 2 q11EdgeS004G021082P07AtanP2 q11EdgeS004G021082P07AtanP3 q11EdgeS004G021082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36e98a2823952e12 : q11EdgeS004G021082P07AtanP4 = N3.frac (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanP4_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP4 = N3.frac (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36e98a2823952e12
  have hBridge2 : q11EdgeS004G021082P07AtanP3 = N3.frac (48750466453925749553785882864488951628825415453511043427358015129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a8c2cfb20d92004
  have hBridge3 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge10 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48750466453925749553785882864488951628825415453511043427358015129 : Int) * (3653083438205701780809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07AtanP3 * (q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P07AtanP3 * (q11EdgeS004G021082P07AtanDown ^ 2)) = q11EdgeS004G021082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07AtanDown ^ 2) 3 q11EdgeS004G021082P07AtanP3 q11EdgeS004G021082P07AtanP4 q11EdgeS004G021082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b10a2c5b407cb763 : q11EdgeS004G021082P07AtanP5 = N3.frac (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanP5_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP5 = N3.frac (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b10a2c5b407cb763
  have hBridge2 : q11EdgeS004G021082P07AtanP4 = N3.frac (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36e98a2823952e12
  have hBridge3 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge10 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178089521607638803541513040922746480762354903964445300830326811148858612044034863859361 : Int) * (3653083438205701780809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07AtanP4 * (q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P07AtanP4 * (q11EdgeS004G021082P07AtanDown ^ 2)) = q11EdgeS004G021082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07AtanDown ^ 2) 4 q11EdgeS004G021082P07AtanP4 q11EdgeS004G021082P07AtanP5 q11EdgeS004G021082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23d2b78c8a695904 : q11EdgeS004G021082P07AtanP6 = N3.frac (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanP6_exact : (q11EdgeS004G021082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P07AtanP6 = N3.frac (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23d2b78c8a695904
  have hBridge2 : q11EdgeS004G021082P07AtanP5 = N3.frac (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b10a2c5b407cb763
  have hBridge3 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60440743197 : Int) * (60440743197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3653083438205701780809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P07AtanDown ^ 2) = (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanDown) := pow_two q11EdgeS004G021082P07AtanDown
  have hBridge10 : (q11EdgeS004G021082P07AtanDown ^ 2) = N3.frac (3653083438205701780809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (650575881902841779241751221722040734821850157238649732994155094335919099668509539544430457384670432224803049 : Int) * (3653083438205701780809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P07AtanP5 * (q11EdgeS004G021082P07AtanDown ^ 2)) = N3.frac (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P07AtanP5 * (q11EdgeS004G021082P07AtanDown ^ 2)) = q11EdgeS004G021082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P07AtanDown ^ 2) 5 q11EdgeS004G021082P07AtanP5 q11EdgeS004G021082P07AtanP6 q11EdgeS004G021082P07AtanP5_exact hBridge19
def q11EdgeS004G021082P07AtanSeries : QI := ⟨((943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947 : Rat) / (5005 * 2 ^ 520)), ((943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G021082P07AtanShifted : QI := ⟨((1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082P07AtanPositive : QI := ⟨((1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082P07AtanValue : QI := ⟨((239797975093 : Rat) / 274877906944), ((479595950187 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fe12c73cce882e83 : q11EdgeS004G021082P07AtanSeries.lo = N3.frac (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4bd9be74eb7ddab : q11EdgeS004G021082P07AtanSeries.hi = N3.frac (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanSeries_exact : atser q11EdgeS004G021082P07AtanRatio = q11EdgeS004G021082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P07AtanRatio q11EdgeS004G021082P07AtanDown q11EdgeS004G021082P07AtanUp q11EdgeS004G021082P07AtanH0 q11EdgeS004G021082P07AtanP6 q11EdgeS004G021082P07AtanSeries
    q11EdgeS004G021082P07AtanDown_exact q11EdgeS004G021082P07AtanUp_exact q11EdgeS004G021082P07AtanH0_exact q11EdgeS004G021082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P07AtanDown = N3.frac (60440743197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P07AtanUp = N3.frac (30220371599) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082P07AtanH0 = N3.frac (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0112632063227252
  have hBridge7 : q11EdgeS004G021082P07AtanP6 = N3.frac (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23d2b78c8a695904
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60440743197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60440743197 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (60440743197 : Int) * (993166637552333441083500917060676313470123684138078806049143248772782367054673863915487159607152397497483051726894650357797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (60027729692128562160643208361778333129588417524817163405364637260942024450321336267503684324966849461588238583285106940548712643657009 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanH0) = N3.frac (60027729692128562160643208361778333129588417524817163405364637260942024450321336267503684324966849461588238583285106940548712643657009) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60440743197 : Int) * (2376607979475339846341293815696847123971025872684700667792217038001363738000141437110333342877798302710414603760012188998592886641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) = N3.frac (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) / (13 : Rat)) = N3.frac (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((60027729692128562160643208361778333129588417524817163405364637260942024450321336267503684324966849461588238583285106940548712643657009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanH0) - ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) / (13 : Rat))) = N3.frac (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((60027729692128562160643208361778333129588417524817163405364637260942024450321336267503684324966849461588238583285106940548712643657009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (143643952567410062447015579531257384622500797639578810012843798949128415824254538950064183331943556166882638123257407332853781255819612931277 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (943397940129605195008504870088771607571883908610537349490696105189309683601297858217435348930739616488787550178858121312984244018868843525287095741311052380237 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanH0) + ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) / (13 : Rat))) = N3.frac (943397940129605195008504870088771607571883908610537349490696105189309683601297858217435348930739616488787550178858121312984244018868843525287095741311052380237) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30220371599 : Int) * 1099511627776 - (60440743197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082P07AtanUp - q11EdgeS004G021082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((943397940129605195008504870088771607571883908610537349490696105189309683601297858217435348930739616488787550178858121312984244018868843525287095741311052380237 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanH0) + ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P07AtanUp - q11EdgeS004G021082P07AtanDown)) = N3.frac (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082P07AtanSeries.lo = N3.frac (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe12c73cce882e83
  have hBridge52 : q11EdgeS004G021082P07AtanSeries.hi = N3.frac (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4bd9be74eb7ddab
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanH0) - ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) / (13 : Rat))) = q11EdgeS004G021082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanH0) + ((q11EdgeS004G021082P07AtanDown * q11EdgeS004G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P07AtanUp - q11EdgeS004G021082P07AtanDown)) = q11EdgeS004G021082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a81cdbe2c06daef8 : q11EdgeS004G021082P07AtanShifted.lo = N3.frac (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cad13e38e6cab35e : q11EdgeS004G021082P07AtanShifted.hi = N3.frac (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanShifted_exact : atanS q11EdgeS004G021082P07AtanReduced = q11EdgeS004G021082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P07AtanReduced q11EdgeS004G021082P07AtanRatio q11EdgeS004G021082P07AtanIndex q11EdgeS004G021082P07AtanSeries q11EdgeS004G021082P07AtanShifted
    q11EdgeS004G021082P07AtanIndex_exact q11EdgeS004G021082P07AtanRatio_exact q11EdgeS004G021082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P07AtanSeries.lo = N3.frac (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe12c73cce882e83
  have hBridge9 : q11EdgeS004G021082P07AtanSeries.hi = N3.frac (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4bd9be74eb7ddab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (943397940129605084402661393183023523369887669542351190165081922713625973711572667388555164254744624939366384582319872813352889110665197227875528760209095296947 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G021082P07AtanSeries.lo) = N3.frac (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (943397940145229546502836411206836501706998705970809083194734285799359764184222843770228275859441748534620327494513055103246884166460560643561933609269034711117 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G021082P07AtanSeries.hi) = N3.frac (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P07AtanShifted.lo = N3.frac (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81cdbe2c06daef8
  have hBridge21 : q11EdgeS004G021082P07AtanShifted.hi = N3.frac (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cad13e38e6cab35e
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G021082P07AtanSeries.lo) = q11EdgeS004G021082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G021082P07AtanSeries.hi) = q11EdgeS004G021082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_93625d36ba7d73f2 : q11EdgeS004G021082P07AtanPositive.lo = N3.frac (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74f9717b46b56489 : q11EdgeS004G021082P07AtanPositive.hi = N3.frac (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P07AtanPositive_exact : atanP q11EdgeS004G021082P07AtanMagnitude = q11EdgeS004G021082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P07AtanMagnitude q11EdgeS004G021082P07AtanReduced q11EdgeS004G021082P07AtanShifted q11EdgeS004G021082P07AtanPositive
    q11EdgeS004G021082P07AtanReduced_exact q11EdgeS004G021082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P07AtanMagnitude = N3.frac (168917283499504512083) (141820393440625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141820393440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141820393440624999999 rfl
  have hInt7 : (1 : Int) * 141820393440625000000 < (168917283499504512083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27096890058879512082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P07AtanShifted.lo = N3.frac (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81cdbe2c06daef8
  have hBridge24 : q11EdgeS004G021082P07AtanShifted.hi = N3.frac (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cad13e38e6cab35e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1144237896656899211127658284800153539065638490125557325371676646285763261836047956088099050844437685958973808116660089165658664122154776971950946707614998495371261264907494589 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P07AtanShifted.hi) = N3.frac (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1144237896655409146304759975648667158569722767929153909734100626529031998459844436153608376499311557012126784304084894586179000361487687103126531250458890562774008752376355651 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P07AtanShifted.lo) = N3.frac (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P07AtanPositive.lo = N3.frac (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93625d36ba7d73f2
  have hBridge46 : q11EdgeS004G021082P07AtanPositive.hi = N3.frac (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f9717b46b56489
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P07AtanShifted.hi) = q11EdgeS004G021082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P07AtanShifted.lo) = q11EdgeS004G021082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P07AtanValue_exact : atanI q11EdgeS004G021082P07AtanArgument = q11EdgeS004G021082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P07AtanArgument q11EdgeS004G021082P07AtanMagnitude q11EdgeS004G021082P07AtanPositive q11EdgeS004G021082P07AtanValue
    q11EdgeS004G021082P07AtanMagnitude_exact q11EdgeS004G021082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P07AtanArgument = N3.frac (168917283499504512083) (141820393440625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141820393440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141820393440624999999 rfl
  have hInt7 : (0 : Int) * 141820393440625000000 ≤ (168917283499504512083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168917283499504512083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P07AtanPositive.lo = N3.frac (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93625d36ba7d73f2
  have hBridge10 : q11EdgeS004G021082P07AtanPositive.hi = N3.frac (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f9717b46b56489
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (959191900372 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335460923985479095620094886098692263357002834275545637669683697576349416894978816756337459467083707322614789974224903102847910378504121985931822851174033615890961025441202176 rfl
  have hInt13 : (1429247989838711558869338229407112956148742933644656736615854723344527533073363338646190498899994241983990283660879143546589026484482122517727250178897773076127063149775395651 : Int) * 1099511627776 < ((959191900372 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1302871075266539910321506557163521112327426509769008289466703632155765548205560797962739221742031323331403995431618912437265326522711517237259105207308654384109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P07AtanPositive.lo) = N3.frac (959191900372) 1099511627776 := root129_rdn_cert (959191900372 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((959191900374 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 335472532656962559622840190181970811938042672125627695040460395070452774396044273243132345014131865274171231066139659231273170817962786235247903480837594486401430671016853503 rfl
  have hInt17 : (1429247989840201623700428198554859431674366663057371219131852889821481566085248795229341748070623069004432690879499913279338784172178431464252231820559959204840270302598948029 : Int) * 1099511627776 ≤ (959191900374 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1302859466595056446318761253080242563746386671918926232095926934661662190704495341475944336194983165379847554339704156308840066083252852987943024577645093513598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G021082P07AtanPositive.hi) = N3.frac (959191900374) 1099511627776 := root129_rup_cert (959191900374 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P07AtanValue.lo = N3.frac (239797975093) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G021082P07AtanValue.hi = N3.frac (479595950187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (959191900372 : Int) * 274877906944 = (239797975093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P07AtanPositive.lo) = q11EdgeS004G021082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (959191900374 : Int) * 549755813888 = (479595950187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P07AtanPositive.hi) = q11EdgeS004G021082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P07 : EV := ⟨⟨((-8830781521 : Rat) / 137438953472), ((-35323126067 : Rat) / 549755813888)⟩, ⟨((437148425643 : Rat) / 2199023255552), ((437148425711 : Rat) / 2199023255552)⟩, ⟨((239797975093 : Rat) / 274877906944), ((479595950187 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G021082P07AtU_exact : edge q11EdgeS004G021082P07U q11EdgeS004G021082Y = q11EdgeS004G021082P07 := by
  refine q11Edge082_exact q11EdgeS004G021082P07U q11EdgeS004G021082Y q11EdgeS004G021082P07LogArgument q11EdgeS004G021082P07AtanArgument q11EdgeS004G021082P07LogValue q11EdgeS004G021082P07AtanValue q11EdgeS004G021082P07
    q11EdgeS004G021082P07LogArgument_exact q11EdgeS004G021082P07AtanArgument_exact q11EdgeS004G021082P07LogValue_exact q11EdgeS004G021082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P07U = N3.frac (168917283499504512083) (180796319401266850625) := rfl
  have hBridge5 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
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
  have hInt17 : 0 < (180796319401266850625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180796319401266850624 rfl
  have hInt18 : (0 : Int) * 180796319401266850625 ≤ (168917283499504512083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168917283499504512083 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P07LogValue.lo = N3.frac (437148425643) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082P07LogValue.hi = N3.frac (437148425711) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (437148425643 : Int) * (2199023255552 : Int) = (437148425643 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) = N3.frac (437148425643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (437148425711 : Int) * (2199023255552 : Int) = (437148425711 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) = N3.frac (437148425711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P07AtanValue.lo = N3.frac (239797975093) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G021082P07AtanValue.hi = N3.frac (479595950187) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((437148425643 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1761874829909 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1761874829909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168917283499504512083 : Int) * (-1761874829909 : Int) * (397575310881593049294485585920000 : Int) = (-297611110134379844512013660290447 : Int) * 180796319401266850625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) - (1 : Rat))) = N3.frac (-297611110134379844512013660290447) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (239797975093 : Int) * (1242422846504978279045267456 : Int) = (850206079348861358108828125 : Int) * 289274111042026961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.lo) = N3.frac (850206079348861358108828125) (1242422846504978279045267456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-297611110134379844512013660290447 : Int) * 1242422846504978279045267456 + (850206079348861358108828125 : Int) * 397575310881593049294485585920000) * (397575310881593049294485585920000 : Int) = (-25545164742744209917188660290447 : Int) * 397575310881593049294485585920000 * 1242422846504978279045267456 := rfl
  have hBridge57 : ((q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.lo)) = N3.frac (-25545164742744209917188660290447) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((437148425711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1761874829841 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1761874829841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (180796319401266850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168917283499504512083 : Int) * (-1761874829841 : Int) * (397575310881593049294485585920000 : Int) = (-297611110122893469234047353468803 : Int) * 180796319401266850625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) - (1 : Rat))) = N3.frac (-297611110122893469234047353468803) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (479595950187 : Int) * (2484845693009956558090534912 : Int) = (1700412158701268226053671875 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.hi) = N3.frac (1700412158701268226053671875) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-297611110122893469234047353468803 : Int) * 2484845693009956558090534912 + (1700412158701268226053671875 : Int) * 397575310881593049294485585920000) * (397575310881593049294485585920000 : Int) = (-25545164730690553065459853468803 : Int) * 397575310881593049294485585920000 * 2484845693009956558090534912 := rfl
  have hBridge77 : ((q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.hi)) = N3.frac (-25545164730690553065459853468803) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (397575310881593049294485585920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-70646252168 : Int) * 397575310881593049294485585920000 ≤ (-25545164742744209917188660290447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211246418767137157107476361904128 rfl
  have hInt80 : (-25545164742744209917188660290447 : Int) * 1099511627776 < ((-70646252168 : Int)+1) * 397575310881593049294485585920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186328892114455892187009224015871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.lo))) = N3.frac (-70646252168) 1099511627776 := root129_rdn_cert (-70646252168 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (397575310881593049294485585920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-70646252134 : Int)-1) * 397575310881593049294485585920000 < (-25545164730690553065459853468803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344397025372242398565499374927871 rfl
  have hInt84 : (-25545164730690553065459853468803 : Int) * 1099511627776 ≤ (-70646252134 : Int) * 397575310881593049294485585920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53178285509350650728986210992128 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.hi))) = N3.frac (-70646252134) 1099511627776 := root129_rup_cert (-70646252134 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P07.g.lo = N3.frac (-8830781521) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-70646252168 : Int) * 137438953472 = (-8830781521 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.lo))) = q11EdgeS004G021082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P07.g.hi = N3.frac (-35323126067) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-70646252134 : Int) * 549755813888 = (-35323126067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P07AtanValue.hi))) = q11EdgeS004G021082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P07.l.lo = N3.frac (437148425643) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (437148425643 : Int) * 2199023255552 = (437148425643 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.lo) = q11EdgeS004G021082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P07.l.hi = N3.frac (437148425711) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (437148425711 : Int) * 2199023255552 = (437148425711 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P07LogValue.hi) = q11EdgeS004G021082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P07.a.lo = N3.frac (239797975093) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (239797975093 : Int) * 274877906944 = (239797975093 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G021082P07AtanValue.lo = q11EdgeS004G021082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P07.a.hi = N3.frac (479595950187) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (479595950187 : Int) * 549755813888 = (479595950187 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G021082P07AtanValue.hi = q11EdgeS004G021082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P07_exact : edge (q11EdgeS004G021082X - pinnedEdge 7) q11EdgeS004G021082Y = q11EdgeS004G021082P07 := by
  rw [q11EdgeS004G021082P07U_exact]
  exact q11EdgeS004G021082P07AtU_exact

end Li2Lean.P0.Q11Data
end
