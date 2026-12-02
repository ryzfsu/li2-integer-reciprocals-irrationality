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
def q11EdgeS001G016082P06U : Rat := ((109706039927561289081 : Rat) / 78271896254945845000)
def q11EdgeS001G016082P06LogArgument : Rat := ((12095597903662789407842427819606449824561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082P06AtanArgument : Rat := ((109706039927561289081 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082P06U_exact : q11EdgeS001G016082X - pinnedEdge 6 = q11EdgeS001G016082P06U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (32 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (109706039927561289081 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 6) = N3.frac (109706039927561289081) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P06U = N3.frac (109706039927561289081) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109706039927561289081 : Int) * 78271896254945845000 = (109706039927561289081 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 6) = q11EdgeS001G016082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P06LogArgument_exact : q11EdgeS001G016082P06U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P06LogArgument := by
  have hBridge1 : q11EdgeS001G016082P06U = N3.frac (109706039927561289081) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109706039927561289081 : Int) * (109706039927561289081 : Int) * (6126489743345005395941623882764025000000 : Int) = (12035415196587671769990865319606449824561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082P06U * q11EdgeS001G016082P06U) = N3.frac (12035415196587671769990865319606449824561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06U ^ 2) = (q11EdgeS001G016082P06U * q11EdgeS001G016082P06U) := pow_two q11EdgeS001G016082P06U
  have hBridge8 : (q11EdgeS001G016082P06U ^ 2) = N3.frac (12035415196587671769990865319606449824561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((12035415196587671769990865319606449824561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (12095597903662789407842427819606449824561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P06U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (12095597903662789407842427819606449824561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P06LogArgument = N3.frac (12095597903662789407842427819606449824561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12095597903662789407842427819606449824561 : Int) * 6126489743345005395941623882764025000000 = (12095597903662789407842427819606449824561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P06U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P06AtanArgument_exact : q11EdgeS001G016082P06U / q11EdgeS001G016082Y = q11EdgeS001G016082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P06U = N3.frac (109706039927561289081) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109706039927561289081 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (109706039927561289081 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P06U / q11EdgeS001G016082Y) = N3.frac (109706039927561289081) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P06AtanArgument = N3.frac (109706039927561289081) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109706039927561289081 : Int) * 7757751418750000000 = (109706039927561289081 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P06U / q11EdgeS001G016082Y) = q11EdgeS001G016082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P06LogK : Int := 1
def q11EdgeS001G016082P06LogDown : Rat := ((542694556635 : Rat) / 549755813888)
def q11EdgeS001G016082P06LogUp : Rat := ((1085389113271 : Rat) / 1099511627776)
def q11EdgeS001G016082P06LogY : Rat := ((-7061257253 : Rat) / 1092450370523)
theorem q11EdgeS001G016082P06LogK_exact : logRed q11EdgeS001G016082P06LogArgument = q11EdgeS001G016082P06LogK := by
  have hBridge1 : q11EdgeS001G016082P06LogArgument = N3.frac (12095597903662789407842427819606449824561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (442625125605063774469156804050503913041 : Int) * 12095597903662789407842427819606449824561 + (-873879785270636174184105108415971313858 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P06LogArgument.num = (12095597903662789407842427819606449824561 : Int) ∧ q11EdgeS001G016082P06LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (442625125605063774469156804050503913041) (-873879785270636174184105108415971313858) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12095597903662789407842427819606449824561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12095597903662789407842427819606449824561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12095597903662789407842427819606449824561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12252979486690010791883247765528050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12095597903662789407842427819606449824561 : Int) * 1 * (12252979486690010791883247765528050000000 : Int) = (12095597903662789407842427819606449824561 : Int) * 6126489743345005395941623882764025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P06LogArgument / pow2z (1 : Int)) = N3.frac (12095597903662789407842427819606449824561) (12252979486690010791883247765528050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12252979486690010791883247765528050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12252979486690010791883247765528049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12095597903662789407842427819606449824561 : Int) * 3 ≤ (4 : Int) * 12252979486690010791883247765528050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12725124235771674944005707603292850526317 rfl
  have hBridge42 : (q11EdgeS001G016082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12252979486690010791883247765528050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12252979486690010791883247765528049999999 rfl
  have hInt45 : (2 : Int) * 12252979486690010791883247765528050000000 ≤ (12095597903662789407842427819606449824561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11780834737608346639760787927763249473683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12095597903662789407842427819606449824561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G016082P06LogDown_exact : rdn (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK) = q11EdgeS001G016082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogArgument = N3.frac (12095597903662789407842427819606449824561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12252979486690010791883247765528050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12095597903662789407842427819606449824561 : Int) * 1 * (12252979486690010791883247765528050000000 : Int) = (12095597903662789407842427819606449824561 : Int) * 6126489743345005395941623882764025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK) = N3.frac (12095597903662789407842427819606449824561) (12252979486690010791883247765528050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12252979486690010791883247765528050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085389113270 : Int) * 12252979486690010791883247765528050000000 ≤ (12095597903662789407842427819606449824561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6276233648630146457075071499311234606336 rfl
  have hInt18 : (12095597903662789407842427819606449824561 : Int) * 1099511627776 < ((1085389113270 : Int)+1) * 12252979486690010791883247765528050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5976745838059864334808176266216815393663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK)) = N3.frac (1085389113270) 1099511627776 := root129_rdn_cert (1085389113270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P06LogDown = N3.frac (542694556635) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085389113270 : Int) * 549755813888 = (542694556635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK)) = q11EdgeS001G016082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P06LogUp_exact : rup (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK) = q11EdgeS001G016082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogArgument = N3.frac (12095597903662789407842427819606449824561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12252979486690010791883247765528050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12095597903662789407842427819606449824561 : Int) * 1 * (12252979486690010791883247765528050000000 : Int) = (12095597903662789407842427819606449824561 : Int) * 6126489743345005395941623882764025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK) = N3.frac (12095597903662789407842427819606449824561) (12252979486690010791883247765528050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12252979486690010791883247765528050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085389113271 : Int)-1) * 12252979486690010791883247765528050000000 < (12095597903662789407842427819606449824561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6276233648630146457075071499311234606335 rfl
  have hInt18 : (12095597903662789407842427819606449824561 : Int) * 1099511627776 ≤ (1085389113271 : Int) * 12252979486690010791883247765528050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5976745838059864334808176266216815393664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK)) = N3.frac (1085389113271) 1099511627776 := root129_rup_cert (1085389113271 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P06LogUp = N3.frac (1085389113271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085389113271 : Int) * 1099511627776 = (1085389113271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P06LogArgument / pow2z q11EdgeS001G016082P06LogK)) = q11EdgeS001G016082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P06LogY_exact : logCoordinate q11EdgeS001G016082P06LogDown = q11EdgeS001G016082P06LogY := by
  have hBridge1 : q11EdgeS001G016082P06LogDown = N3.frac (542694556635) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542694556635 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7061257253 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P06LogDown - (1 : Rat)) = N3.frac (-7061257253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542694556635 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092450370523 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P06LogDown + (1 : Rat)) = N3.frac (1092450370523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7061257253 : Int) * 549755813888 * (1092450370523 : Int) = (-7061257253 : Int) * 549755813888 * (1092450370523 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P06LogDown - (1 : Rat)) / (q11EdgeS001G016082P06LogDown + (1 : Rat))) = N3.frac (-7061257253) (1092450370523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P06LogDown = ((q11EdgeS001G016082P06LogDown - (1 : Rat)) / (q11EdgeS001G016082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P06LogDown = N3.frac (-7061257253) (1092450370523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt23 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7061257253 : Int) * 1092450370523 = (-7061257253 : Int) * 1092450370523 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P06LogDown = q11EdgeS001G016082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P06LogH0 : Rat := ((8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572 : Rat) / 8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785)
def q11EdgeS001G016082P06LogH1 : Rat := ((2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643 : Rat) / 7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665)
def q11EdgeS001G016082P06LogH2 : Rat := ((1178030386813616378059357092452832566411725043485547148584546437934644251232 : Rat) / 5889976157796313240630219947838550597601550582035705732502246193923732490385)
def q11EdgeS001G016082P06LogH3 : Rat := ((141012032519748870041733624593741906565455103432959 : Rat) / 987052152309903994765552847914039973760862854771813)
def q11EdgeS001G016082P06LogH4 : Rat := ((13128374684800177266182900 : Rat) / 118151333393528158742059371)
def q11EdgeS001G016082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P06LogP1 : Rat := ((49861353993045106009 : Rat) / 1193447812055839987293529)
def q11EdgeS001G016082P06LogP2 : Rat := ((2486154622019755137412922922426047908081 : Rat) / 1424317680100871565318258077798037480174405273841)
def q11EdgeS001G016082P06LogP3 : Rat := ((123963035689972264058482322721315196646859121936209332758729 : Rat) / 1699848818988834990080871557817763520231327729303233977634125885692274889)
def q11EdgeS001G016082P06LogP4 : Rat := ((6180964804590191536375157157692736386714457838214275102609104685344196225102561 : Rat) / 2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281)
def q11EdgeS001G016082P06LogP5 : Rat := ((308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049 : Rat) / 2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649)
def q11EdgeS001G016082P06LogP6 : Rat := ((15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441 : Rat) / 2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321)
theorem q11EdgeS001G016082P06LogH6_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 6 0 = q11EdgeS001G016082P06LogH6 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P06LogH5_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 5 1 = q11EdgeS001G016082P06LogH5 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49861353993045106009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193447812055839987293529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH6)) = q11EdgeS001G016082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 5 0 q11EdgeS001G016082P06LogH6 q11EdgeS001G016082P06LogH5 q11EdgeS001G016082P06LogH6_exact hBridge32
theorem q11EdgeS001G016082P06LogH4_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 4 2 = q11EdgeS001G016082P06LogH4 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH4 = N3.frac (13128374684800177266182900) (118151333393528158742059371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13127925932614239860228819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49861353993045106009 : Int) * (1 : Int) * (13127925932614239860228819 : Int) = (49861353993045106009 : Int) * 1193447812055839987293529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH5) = N3.frac (49861353993045106009) (13127925932614239860228819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13127925932614239860228819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118151333393528158742059371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13127925932614239860228819 + (49861353993045106009 : Int) * 9) * (118151333393528158742059371 : Int) = (13128374684800177266182900 : Int) * 9 * 13127925932614239860228819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH5)) = N3.frac (13128374684800177266182900) (118151333393528158742059371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118151333393528158742059371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118151333393528158742059371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13128374684800177266182900 : Int) * 118151333393528158742059371 = (13128374684800177266182900 : Int) * 118151333393528158742059371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH5)) = q11EdgeS001G016082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 4 1 q11EdgeS001G016082P06LogH5 q11EdgeS001G016082P06LogH4 q11EdgeS001G016082P06LogH5_exact hBridge32
theorem q11EdgeS001G016082P06LogH3_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 3 3 = q11EdgeS001G016082P06LogH3 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH3 = N3.frac (141012032519748870041733624593741906565455103432959) (987052152309903994765552847914039973760862854771813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P06LogH4 = N3.frac (13128374684800177266182900) (118151333393528158742059371) := rfl
  have hInt19 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118151333393528158742059371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141007450329986284966507549702005710537266122110259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49861353993045106009 : Int) * (13128374684800177266182900 : Int) * (141007450329986284966507549702005710537266122110259 : Int) = (654598537512153603724984533742289741283046100 : Int) * 1193447812055839987293529 * 118151333393528158742059371 := rfl
  have hBridge23 : ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH4) = N3.frac (654598537512153603724984533742289741283046100) (141007450329986284966507549702005710537266122110259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141007450329986284966507549702005710537266122110259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (987052152309903994765552847914039973760862854771813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141007450329986284966507549702005710537266122110259 + (654598537512153603724984533742289741283046100 : Int) * 7) * (987052152309903994765552847914039973760862854771813 : Int) = (141012032519748870041733624593741906565455103432959 : Int) * 7 * 141007450329986284966507549702005710537266122110259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH4)) = N3.frac (141012032519748870041733624593741906565455103432959) (987052152309903994765552847914039973760862854771813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (987052152309903994765552847914039973760862854771813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (987052152309903994765552847914039973760862854771813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141012032519748870041733624593741906565455103432959 : Int) * 987052152309903994765552847914039973760862854771813 = (141012032519748870041733624593741906565455103432959 : Int) * 987052152309903994765552847914039973760862854771813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH4)) = q11EdgeS001G016082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 3 2 q11EdgeS001G016082P06LogH4 q11EdgeS001G016082P06LogH3 q11EdgeS001G016082P06LogH4_exact hBridge32
theorem q11EdgeS001G016082P06LogH2_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 2 4 = q11EdgeS001G016082P06LogH2 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH2 = N3.frac (1178030386813616378059357092452832566411725043485547148584546437934644251232) (5889976157796313240630219947838550597601550582035705732502246193923732490385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P06LogH3 = N3.frac (141012032519748870041733624593741906565455103432959) (987052152309903994765552847914039973760862854771813) := rfl
  have hInt19 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (987052152309903994765552847914039973760862854771813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1177995231559262648126043989567710119520310116407141146500449238784746498077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49861353993045106009 : Int) * (141012032519748870041733624593741906565455103432959 : Int) * (1177995231559262648126043989567710119520310116407141146500449238784746498077 : Int) = (7031050870745986662620577024489378282985415681200416819439829979550631 : Int) * 1193447812055839987293529 * 987052152309903994765552847914039973760862854771813 := rfl
  have hBridge23 : ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH3) = N3.frac (7031050870745986662620577024489378282985415681200416819439829979550631) (1177995231559262648126043989567710119520310116407141146500449238784746498077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1177995231559262648126043989567710119520310116407141146500449238784746498077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5889976157796313240630219947838550597601550582035705732502246193923732490385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1177995231559262648126043989567710119520310116407141146500449238784746498077 + (7031050870745986662620577024489378282985415681200416819439829979550631 : Int) * 5) * (5889976157796313240630219947838550597601550582035705732502246193923732490385 : Int) = (1178030386813616378059357092452832566411725043485547148584546437934644251232 : Int) * 5 * 1177995231559262648126043989567710119520310116407141146500449238784746498077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH3)) = N3.frac (1178030386813616378059357092452832566411725043485547148584546437934644251232) (5889976157796313240630219947838550597601550582035705732502246193923732490385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5889976157796313240630219947838550597601550582035705732502246193923732490385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5889976157796313240630219947838550597601550582035705732502246193923732490385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1178030386813616378059357092452832566411725043485547148584546437934644251232 : Int) * 5889976157796313240630219947838550597601550582035705732502246193923732490385 = (1178030386813616378059357092452832566411725043485547148584546437934644251232 : Int) * 5889976157796313240630219947838550597601550582035705732502246193923732490385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH3)) = q11EdgeS001G016082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 2 3 q11EdgeS001G016082P06LogH3 q11EdgeS001G016082P06LogH2 q11EdgeS001G016082P06LogH3_exact hBridge32
theorem q11EdgeS001G016082P06LogH1_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 1 5 = q11EdgeS001G016082P06LogH1 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH1 = N3.frac (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643) (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P06LogH2 = N3.frac (1178030386813616378059357092452832566411725043485547148584546437934644251232) (5889976157796313240630219947838550597601550582035705732502246193923732490385) := rfl
  have hInt19 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5889976157796313240630219947838550597601550582035705732502246193923732490385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49861353993045106009 : Int) * (1178030386813616378059357092452832566411725043485547148584546437934644251232 : Int) * (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) = (58738190131477581788150010814457206012960095476832245322382823312260479698091576374383868853088 : Int) * 1193447812055839987293529 * 5889976157796313240630219947838550597601550582035705732502246193923732490385 := rfl
  have hBridge23 : ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH2) = N3.frac (58738190131477581788150010814457206012960095476832245322382823312260479698091576374383868853088) (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 + (58738190131477581788150010814457206012960095476832245322382823312260479698091576374383868853088 : Int) * 3) * (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) = (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643 : Int) * 3 * 7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH2)) = N3.frac (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643) (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643 : Int) * 7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 = (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643 : Int) * 7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH2)) = q11EdgeS001G016082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 1 4 q11EdgeS001G016082P06LogH2 q11EdgeS001G016082P06LogH1 q11EdgeS001G016082P06LogH2_exact hBridge32
theorem q11EdgeS001G016082P06LogH0_exact : hsum (q11EdgeS001G016082P06LogY ^ 2) 0 6 = q11EdgeS001G016082P06LogH0 := by
  have hBridge1 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt2 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge6 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge8 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P06LogH0 = N3.frac (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572) (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P06LogH1 = N3.frac (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643) (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665) := rfl
  have hInt19 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49861353993045106009 : Int) * (2343185124384489135084221613161876364826765014920761581036910645375550863285845362219979483590592643 : Int) * (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) = (116834382958172440732205922609113336554568618643760783383439658694341535142574788157527034478988777111851126123070491787 : Int) * 1193447812055839987293529 * 7029379158583072972507300389453185722862256164475854246374764787656715808418441811930815299165218665 := rfl
  have hBridge23 : ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH1) = N3.frac (116834382958172440732205922609113336554568618643760783383439658694341535142574788157527034478988777111851126123070491787) (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 + (116834382958172440732205922609113336554568618643760783383439658694341535142574788157527034478988777111851126123070491787 : Int) * 1) * (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) = (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572 : Int) * 1 * 8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH1)) = N3.frac (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572) (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572 : Int) * 8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 = (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572 : Int) * 8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P06LogY ^ 2) * q11EdgeS001G016082P06LogH1)) = q11EdgeS001G016082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 0 5 q11EdgeS001G016082P06LogH1 q11EdgeS001G016082P06LogH0 q11EdgeS001G016082P06LogH1_exact hBridge32
theorem q11EdgeS001G016082P06LogP0_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P06LogP0 := by
  have hBridge1 : q11EdgeS001G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P06LogP1_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P06LogP1 := by
  have hBridge1 : q11EdgeS001G016082P06LogP1 = N3.frac (49861353993045106009) (1193447812055839987293529) := rfl
  have hBridge2 : q11EdgeS001G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt4 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge8 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge10 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (49861353993045106009 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1 * 1193447812055839987293529 := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogP0 * (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49861353993045106009 : Int) * 1193447812055839987293529 = (49861353993045106009 : Int) * 1193447812055839987293529 := rfl
  have hBridge19 : (q11EdgeS001G016082P06LogP0 * (q11EdgeS001G016082P06LogY ^ 2)) = q11EdgeS001G016082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 0 q11EdgeS001G016082P06LogP0 q11EdgeS001G016082P06LogP1 q11EdgeS001G016082P06LogP0_exact hBridge19
theorem q11EdgeS001G016082P06LogP2_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P06LogP2 := by
  have hBridge1 : q11EdgeS001G016082P06LogP2 = N3.frac (2486154622019755137412922922426047908081) (1424317680100871565318258077798037480174405273841) := rfl
  have hBridge2 : q11EdgeS001G016082P06LogP1 = N3.frac (49861353993045106009) (1193447812055839987293529) := rfl
  have hBridge3 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt4 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge8 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge10 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge9.trans hBridge8
  have hInt11 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1424317680100871565318258077798037480174405273841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49861353993045106009 : Int) * (49861353993045106009 : Int) * (1424317680100871565318258077798037480174405273841 : Int) = (2486154622019755137412922922426047908081 : Int) * 1193447812055839987293529 * 1193447812055839987293529 := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogP1 * (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (2486154622019755137412922922426047908081) (1424317680100871565318258077798037480174405273841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424317680100871565318258077798037480174405273841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1424317680100871565318258077798037480174405273841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2486154622019755137412922922426047908081 : Int) * 1424317680100871565318258077798037480174405273841 = (2486154622019755137412922922426047908081 : Int) * 1424317680100871565318258077798037480174405273841 := rfl
  have hBridge19 : (q11EdgeS001G016082P06LogP1 * (q11EdgeS001G016082P06LogY ^ 2)) = q11EdgeS001G016082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 1 q11EdgeS001G016082P06LogP1 q11EdgeS001G016082P06LogP2 q11EdgeS001G016082P06LogP1_exact hBridge19
theorem q11EdgeS001G016082P06LogP3_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P06LogP3 := by
  have hBridge1 : q11EdgeS001G016082P06LogP3 = N3.frac (123963035689972264058482322721315196646859121936209332758729) (1699848818988834990080871557817763520231327729303233977634125885692274889) := rfl
  have hBridge2 : q11EdgeS001G016082P06LogP2 = N3.frac (2486154622019755137412922922426047908081) (1424317680100871565318258077798037480174405273841) := rfl
  have hBridge3 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt4 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge8 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge10 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge9.trans hBridge8
  have hInt11 : (1424317680100871565318258077798037480174405273841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1699848818988834990080871557817763520231327729303233977634125885692274889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2486154622019755137412922922426047908081 : Int) * (49861353993045106009 : Int) * (1699848818988834990080871557817763520231327729303233977634125885692274889 : Int) = (123963035689972264058482322721315196646859121936209332758729 : Int) * 1424317680100871565318258077798037480174405273841 * 1193447812055839987293529 := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogP2 * (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (123963035689972264058482322721315196646859121936209332758729) (1699848818988834990080871557817763520231327729303233977634125885692274889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1699848818988834990080871557817763520231327729303233977634125885692274889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1699848818988834990080871557817763520231327729303233977634125885692274889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123963035689972264058482322721315196646859121936209332758729 : Int) * 1699848818988834990080871557817763520231327729303233977634125885692274889 = (123963035689972264058482322721315196646859121936209332758729 : Int) * 1699848818988834990080871557817763520231327729303233977634125885692274889 := rfl
  have hBridge19 : (q11EdgeS001G016082P06LogP2 * (q11EdgeS001G016082P06LogY ^ 2)) = q11EdgeS001G016082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 2 q11EdgeS001G016082P06LogP2 q11EdgeS001G016082P06LogP3 q11EdgeS001G016082P06LogP2_exact hBridge19
theorem q11EdgeS001G016082P06LogP4_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P06LogP4 := by
  have hBridge1 : q11EdgeS001G016082P06LogP4 = N3.frac (6180964804590191536375157157692736386714457838214275102609104685344196225102561) (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281) := rfl
  have hBridge2 : q11EdgeS001G016082P06LogP3 = N3.frac (123963035689972264058482322721315196646859121936209332758729) (1699848818988834990080871557817763520231327729303233977634125885692274889) := rfl
  have hBridge3 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt4 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge8 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge10 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge9.trans hBridge8
  have hInt11 : (1699848818988834990080871557817763520231327729303233977634125885692274889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123963035689972264058482322721315196646859121936209332758729 : Int) * (49861353993045106009 : Int) * (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 : Int) = (6180964804590191536375157157692736386714457838214275102609104685344196225102561 : Int) * 1699848818988834990080871557817763520231327729303233977634125885692274889 * 1193447812055839987293529 := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogP3 * (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (6180964804590191536375157157692736386714457838214275102609104685344196225102561) (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6180964804590191536375157157692736386714457838214275102609104685344196225102561 : Int) * 2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 = (6180964804590191536375157157692736386714457838214275102609104685344196225102561 : Int) * 2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 := rfl
  have hBridge19 : (q11EdgeS001G016082P06LogP3 * (q11EdgeS001G016082P06LogY ^ 2)) = q11EdgeS001G016082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 3 q11EdgeS001G016082P06LogP3 q11EdgeS001G016082P06LogP4 q11EdgeS001G016082P06LogP3_exact hBridge19
theorem q11EdgeS001G016082P06LogP5_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P06LogP5 := by
  have hBridge1 : q11EdgeS001G016082P06LogP5 = N3.frac (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049) (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649) := rfl
  have hBridge2 : q11EdgeS001G016082P06LogP4 = N3.frac (6180964804590191536375157157692736386714457838214275102609104685344196225102561) (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281) := rfl
  have hBridge3 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt4 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge8 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge10 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge9.trans hBridge8
  have hInt11 : (2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6180964804590191536375157157692736386714457838214275102609104685344196225102561 : Int) * (49861353993045106009 : Int) * (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 : Int) = (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049 : Int) * 2028680853847928707794314686710876110494157623225354760858517976235704418013980320903554198893281 * 1193447812055839987293529 := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogP4 * (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049) (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049 : Int) * 2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 = (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049 : Int) * 2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 := rfl
  have hBridge19 : (q11EdgeS001G016082P06LogP4 * (q11EdgeS001G016082P06LogY ^ 2)) = q11EdgeS001G016082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 4 q11EdgeS001G016082P06LogP4 q11EdgeS001G016082P06LogP5 q11EdgeS001G016082P06LogP4_exact hBridge19
theorem q11EdgeS001G016082P06LogP6_exact : (q11EdgeS001G016082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P06LogP6 := by
  have hBridge1 : q11EdgeS001G016082P06LogP6 = N3.frac (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441) (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321) := rfl
  have hBridge2 : q11EdgeS001G016082P06LogP5 = N3.frac (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049) (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649) := rfl
  have hBridge3 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hInt4 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge8 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge10 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge9.trans hBridge8
  have hInt11 : (2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (308191274140224410144978775511476713768932627468969263692759580257448609227312184234903315142389049 : Int) * (49861353993045106009 : Int) * (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 : Int) = (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441 : Int) * 2421124726384383810150606110263850567122324444665581101364475821205612344189826166077637930745334955285667585874292878649 * 1193447812055839987293529 := rfl
  have hBridge15 : (q11EdgeS001G016082P06LogP5 * (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441) (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441 : Int) * 2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 = (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441 : Int) * 2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 := rfl
  have hBridge19 : (q11EdgeS001G016082P06LogP5 * (q11EdgeS001G016082P06LogY ^ 2)) = q11EdgeS001G016082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06LogY ^ 2) 5 q11EdgeS001G016082P06LogP5 q11EdgeS001G016082P06LogP6 q11EdgeS001G016082P06LogP5_exact hBridge19
def q11EdgeS001G016082P06LogPositive : QI := ⟨((373954694407 : Rat) / 549755813888), ((46744336801 : Rat) / 68719476736)⟩
theorem q11EdgeS001G016082P06LogPositive_exact : logPos q11EdgeS001G016082P06LogArgument q11EdgeS001G016082P06LogK = q11EdgeS001G016082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P06LogArgument q11EdgeS001G016082P06LogK q11EdgeS001G016082P06LogDown q11EdgeS001G016082P06LogUp q11EdgeS001G016082P06LogY q11EdgeS001G016082P06LogH0 q11EdgeS001G016082P06LogP6 q11EdgeS001G016082P06LogPositive
    q11EdgeS001G016082P06LogDown_exact q11EdgeS001G016082P06LogUp_exact q11EdgeS001G016082P06LogY_exact q11EdgeS001G016082P06LogH0_exact q11EdgeS001G016082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06LogDown = N3.frac (542694556635) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082P06LogUp = N3.frac (1085389113271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P06LogY = N3.frac (-7061257253) (1092450370523) := rfl
  have hBridge7 : q11EdgeS001G016082P06LogH0 = N3.frac (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572) (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785) := rfl
  have hBridge8 : q11EdgeS001G016082P06LogP6 = N3.frac (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441) (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542694556635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542694556634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092450370523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092450370522 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7061257253 : Int) * 1 < (0 : Int) * 1092450370523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7061257252 rfl
  have hBridge16 : q11EdgeS001G016082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082P06LogY) = N3.frac (7061257253) (1092450370523) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7061257253) (1092450370523))
  have hInt18 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7061257253 : Int) * (8389314011304848074612582377986851328415408769384882277011292160136141114152890240247172957067064608841950036180547895010572 : Int) * (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) = (-59239104410020882460921182481619641481405990169778804327097141928663363909743597159858262555835267576604827623643506241157284046678716 : Int) * 1092450370523 * 8389197176921889902171850172064242215078854200766238516227908720477446772617747665459015430032585620064838185054424824518785 := rfl
  have hBridge22 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0) = N3.frac (-59239104410020882460921182481619641481405990169778804327097141928663363909743597159858262555835267576604827623643506241157284046678716) (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59239104410020882460921182481619641481405990169778804327097141928663363909743597159858262555835267576604827623643506241157284046678716 : Int) * (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) = (-118478208820041764921842364963239282962811980339557608654194283857326727819487194319716525111670535153209655247287012482314568093357432 : Int) * 1 * 9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) = N3.frac (-118478208820041764921842364963239282962811980339557608654194283857326727819487194319716525111670535153209655247287012482314568093357432) (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3156620059424530824778222384807073180356318058356716689883627877686122810694672418275809161826901694599308096428720599506989892737447096599556186527109063883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7061257253 : Int) * (15366834217473337313083497606755439163362116592252423978836256797087588166550467721343392688871806778962565093725695441 : Int) * (3156620059424530824778222384807073180356318058356716689883627877686122810694672418275809161826901694599308096428720599506989892737447096599556186527109063883 : Int) = (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * 1092450370523 * 2889486007417737103149817121540925310676048488017943854648740923310622621513887891514967214999958159338927203708541626442419184780048051939962321 := rfl
  have hBridge32 : ((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) = N3.frac (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573) (3156620059424530824778222384807073180356318058356716689883627877686122810694672418275809161826901694599308096428720599506989892737447096599556186527109063883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092450370523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7061257253 : Int) * (-7061257253 : Int) * (1193447812055839987293529 : Int) = (49861353993045106009 : Int) * 1092450370523 * 1092450370523 := rfl
  have hBridge37 : (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) = N3.frac (49861353993045106009) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082P06LogY ^ 2) = (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogY) := pow_two q11EdgeS001G016082P06LogY
  have hBridge39 : (q11EdgeS001G016082P06LogY ^ 2) = N3.frac (49861353993045106009) (1193447812055839987293529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193447812055839987293529 - (49861353993045106009 : Int) * 1) * (1193447812055839987293529 : Int) = (1193397950701846942187520 : Int) * 1 * 1193447812055839987293529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2)) = N3.frac (1193397950701846942187520) (1193447812055839987293529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3156620059424530824778222384807073180356318058356716689883627877686122810694672418275809161826901694599308096428720599506989892737447096599556186527109063883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193447812055839987293529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3156488178207258837886885828986090777285908527780921066044010601969060468813818958236895040565691744623470734037737324494657690018649125376179036658639831040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1193397950701846942187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * 1193447812055839987293529 * (3156488178207258837886885828986090777285908527780921066044010601969060468813818958236895040565691744623470734037737324494657690018649125376179036658639831040 : Int) = (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * 3156620059424530824778222384807073180356318058356716689883627877686122810694672418275809161826901694599308096428720599506989892737447096599556186527109063883 * (1193397950701846942187520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))) = N3.frac (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573) (3156488178207258837886885828986090777285908527780921066044010601969060468813818958236895040565691744623470734037737324494657690018649125376179036658639831040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3156488178207258837886885828986090777285908527780921066044010601969060468813818958236895040565691744623470734037737324494657690018649125376179036658639831040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * (1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 : Int) = (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * 1 * 3156488178207258837886885828986090777285908527780921066044010601969060468813818958236895040565691744623470734037737324494657690018649125376179036658639831040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2)))) = N3.frac (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573) (1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G016082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G016082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G016082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085389113271 : Int) * 549755813888 - (542694556635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G016082P06LogUp - q11EdgeS001G016082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085389113270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542694556635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085389113270 : Int) = (1 : Int) * 1099511627776 * (542694556635 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082P06LogUp - q11EdgeS001G016082P06LogDown) / q11EdgeS001G016082P06LogDown) = N3.frac (1) (1085389113270) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-118478208820041764921842364963239282962811980339557608654194283857326727819487194319716525111670535153209655247287012482314568093357432 : Int) * 1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 - (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * 9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555) * (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 : Int) = (-61208507189897545345588469291282378964173844716300035013651539455531281197233138527317715181664410692067440628589018705038543572525594237731251353629954463 : Int) * 9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 * 1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) = N3.frac (-61208507189897545345588469291282378964173844716300035013651539455531281197233138527317715181664410692067440628589018705038543572525594237731251353629954463) (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-61208507189897545345588469291282378964173844716300035013651539455531281197233138527317715181664410692067440628589018705038543572525594237731251353629954463 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560) * (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 : Int) = (307145863971981235275031940195865100404995269913917325608846492537002973423311489665741924486879924490247197821077369773206159654443916212053546124709203111943750362117777 : Int) * 4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogK : Rat) * L2.lo)) = N3.frac (307145863971981235275031940195865100404995269913917325608846492537002973423311489665741924486879924490247197821077369773206159654443916212053546124709203111943750362117777) (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (946946453462177651366065748695827233185772558334276319813203180590718140644145687471068512169707523387041220211321197348397307005594737612853710997591949312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-118478208820041764921842364963239282962811980339557608654194283857326727819487194319716525111670535153209655247287012482314568093357432 : Int) * 1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 + (108509169573782182436126379270309986589490997652474072427388636807805281217331462187878414527923218005163980583555191725230283573 : Int) * 9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555) * (946946453462177651366065748695827233185772558334276319813203180590718140644145687471068512169707523387041220211321197348397307005594737612853710997591949312 : Int) = (-12241701437979509069117693728045472304296150019908351878358323983717059056477740792597178866966544677615733500263706307499847108308342147280020200449650605 : Int) * 9164781564318824208257049942892022711622112529289372297562172629999009564211268967776419655409872342603554178546745240466195928423774555 * 1578244089103629418943442914493045388642954263890460533022005300984530234406909479118447520282845872311735367018868662247328845009324562688089518329319915520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) = N3.frac (-12241701437979509069117693728045472304296150019908351878358323983717059056477740792597178866966544677615733500263706307499847108308342147280020200449650605) (946946453462177651366065748695827233185772558334276319813203180590718140644145687471068512169707523387041220211321197348397307005594737612853710997591949312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (946946453462177651366065748695827233185772558334276319813203180590718140644145687471068512169707523387041220211321197348397307005594737612853710997591949312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085389113270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12241701437979509069117693728045472304296150019908351878358323983717059056477740792597178866966544677615733500263706307499847108308342147280020200449650605 : Int) * 1085389113270 + (1 : Int) * 946946453462177651366065748695827233185772558334276319813203180590718140644145687471068512169707523387041220211321197348397307005594737612853710997591949312) * (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 : Int) = (-61208507185535301234767833988340303771464760604883408577733263982901370838677307436919346829931248727234948997475935776158569568618867606372495830427430497 : Int) * 946946453462177651366065748695827233185772558334276319813203180590718140644145687471068512169707523387041220211321197348397307005594737612853710997591949312 * 1085389113270 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogUp - q11EdgeS001G016082P06LogDown) / q11EdgeS001G016082P06LogDown)) = N3.frac (-61208507185535301234767833988340303771464760604883408577733263982901370838677307436919346829931248727234948997475935776158569568618867606372495830427430497) (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-61208507185535301234767833988340303771464760604883408577733263982901370838677307436919346829931248727234948997475935776158569568618867606372495830427430497 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560) * (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 : Int) = (307145863972397251292521885375828494899008046560998296621138127884779509597858861243324470630884163610939244386320291654482784344019429347782452952467085960117298922735983 : Int) * 4734732267310888256830328743479136165928862791671381599066015902953590703220728437355342560848537616935206101056605986741986535027973688064268554987959746560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogUp - q11EdgeS001G016082P06LogDown) / q11EdgeS001G016082P06LogDown)) + ((q11EdgeS001G016082P06LogK : Rat) * L2.hi)) = N3.frac (307145863972397251292521885375828494899008046560998296621138127884779509597858861243324470630884163610939244386320291654482784344019429347782452952467085960117298922735983) (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747909388814 : Int) * 451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 ≤ (307145863971981235275031940195865100404995269913917325608846492537002973423311489665741924486879924490247197821077369773206159654443916212053546124709203111943750362117777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100581766156898832926536149270852541586290631227997321147595015249621542951801436229353953567372710838210328428575274725555067464060468878538811175893708002306435896573952 rfl
  have hInt115 : (307145863971981235275031940195865100404995269913917325608846492537002973423311489665741924486879924490247197821077369773206159654443916212053546124709203111943750362117777 : Int) * 1099511627776 < ((747909388814 : Int)+1) * 451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350957489682533717201478295412140027948856348263368264090481757721874152469486905040648655766479829839356781733836032298636458474734018890041487723562291997693564103426047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogK : Rat) * L2.lo))) = N3.frac (747909388814) 1099511627776 := root129_rdn_cert (747909388814 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747909388816 : Int)-1) * 451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 < (307145863972397251292521885375828494899008046560998296621138127884779509597858861243324470630884163610939244386320291654482784344019429347782452952467085960117298922735983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106456958888724793333078844794283909424661568336078221172317393853654430820615476760084402469971212727678040811033797075566687861026351555068743087247154433811923817463807 rfl
  have hInt119 : (307145863972397251292521885375828494899008046560998296621138127884779509597858861243324470630884163610939244386320291654482784344019429347782452952467085960117298922735983 : Int) * 1099511627776 ≤ (747909388816 : Int) * 451539255839432550128014444682992569535146979491365585238076772971495695421288341270002609333852540677567110162411307024191525938794487768580298899456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345082296950707756794935599888708660110485411155287364065759379117841264600672864509918206863881327949889069351377509948624838077768136213511555812208845566188076182536192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogUp - q11EdgeS001G016082P06LogDown) / q11EdgeS001G016082P06LogDown)) + ((q11EdgeS001G016082P06LogK : Rat) * L2.hi))) = N3.frac (747909388816) 1099511627776 := root129_rup_cert (747909388816 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082P06LogPositive.lo = N3.frac (373954694407) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G016082P06LogPositive.hi = N3.frac (46744336801) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747909388814 : Int) * 549755813888 = (373954694407 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogK : Rat) * L2.lo))) = q11EdgeS001G016082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747909388816 : Int) * 68719476736 = (46744336801 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082P06LogY * q11EdgeS001G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P06LogY) * q11EdgeS001G016082P06LogP6) / ((1 : Rat) - (q11EdgeS001G016082P06LogY ^ 2))))) + ((q11EdgeS001G016082P06LogUp - q11EdgeS001G016082P06LogDown) / q11EdgeS001G016082P06LogDown)) + ((q11EdgeS001G016082P06LogK : Rat) * L2.hi))) = q11EdgeS001G016082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082P06LogValue : QI := ⟨((373954694407 : Rat) / 549755813888), ((46744336801 : Rat) / 68719476736)⟩
theorem q11EdgeS001G016082P06LogValue_exact : logI q11EdgeS001G016082P06LogArgument = q11EdgeS001G016082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P06LogArgument q11EdgeS001G016082P06LogK q11EdgeS001G016082P06LogPositive q11EdgeS001G016082P06LogValue q11EdgeS001G016082P06LogK_exact q11EdgeS001G016082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06LogArgument = N3.frac (12095597903662789407842427819606449824561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (12095597903662789407842427819606449824561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12095597903662789407842427819606449824560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P06LogPositive.lo = N3.frac (373954694407) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G016082P06LogPositive.hi = N3.frac (46744336801) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G016082P06LogValue.lo = N3.frac (373954694407) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G016082P06LogValue.hi = N3.frac (46744336801) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373954694407 : Int) * 549755813888 = (373954694407 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G016082P06LogPositive.lo = q11EdgeS001G016082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46744336801 : Int) * 68719476736 = (46744336801 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G016082P06LogPositive.hi = q11EdgeS001G016082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P06AtanMagnitude : Rat := ((109706039927561289081 : Rat) / 7757751418750000000)
def q11EdgeS001G016082P06AtanReduced : Rat := ((7757751418750000000 : Rat) / 109706039927561289081)
def q11EdgeS001G016082P06AtanRatio : Rat := ((7757751418750000000 : Rat) / 109706039927561289081)
def q11EdgeS001G016082P06AtanDown : Rat := ((38875425163 : Rat) / 549755813888)
def q11EdgeS001G016082P06AtanUp : Rat := ((77750850327 : Rat) / 1099511627776)
def q11EdgeS001G016082P06AtanIndex : Nat := 0
theorem q11EdgeS001G016082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P06AtanArgument = q11EdgeS001G016082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P06AtanArgument = N3.frac (109706039927561289081) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (109706039927561289081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109706039927561289081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P06AtanMagnitude = N3.frac (109706039927561289081) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109706039927561289081 : Int) * 7757751418750000000 = (109706039927561289081 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082P06AtanArgument = q11EdgeS001G016082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P06AtanMagnitude = q11EdgeS001G016082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P06AtanMagnitude = N3.frac (109706039927561289081) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (109706039927561289081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101948288508811289080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (109706039927561289081 : Int) = (7757751418750000000 : Int) * 1 * (109706039927561289081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P06AtanMagnitude) = N3.frac (7757751418750000000) (109706039927561289081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P06AtanReduced = N3.frac (7757751418750000000) (109706039927561289081) := rfl
  have hInt14 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 109706039927561289081 = (7757751418750000000 : Int) * 109706039927561289081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P06AtanMagnitude) = q11EdgeS001G016082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P06AtanIndex_exact : atIdx q11EdgeS001G016082P06AtanReduced = q11EdgeS001G016082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P06AtanReduced = N3.frac (7757751418750000000) (109706039927561289081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109706039927561289081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109706039927561289080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 109706039927561289081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47644028577561289080 rfl
  have hBridge13 : q11EdgeS001G016082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P06AtanIndex]
theorem q11EdgeS001G016082P06AtanRatio_exact : (q11EdgeS001G016082P06AtanReduced - (q11EdgeS001G016082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P06AtanReduced * ((q11EdgeS001G016082P06AtanIndex : Rat) / 4)) = q11EdgeS001G016082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P06AtanReduced = N3.frac (7757751418750000000) (109706039927561289081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 109706039927561289081) * (109706039927561289081 : Int) = (7757751418750000000 : Int) * 109706039927561289081 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P06AtanReduced - ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (109706039927561289081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109706039927561289081 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P06AtanReduced * ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P06AtanReduced * ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (109706039927561289081 : Int) = (7757751418750000000 : Int) * 109706039927561289081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P06AtanReduced - ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P06AtanReduced * ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (109706039927561289081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P06AtanRatio = N3.frac (7757751418750000000) (109706039927561289081) := rfl
  have hInt35 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109706039927561289081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 109706039927561289081 = (7757751418750000000 : Int) * 109706039927561289081 := rfl
  have hBridge38 : ((q11EdgeS001G016082P06AtanReduced - ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P06AtanReduced * ((q11EdgeS001G016082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P06AtanDown_exact : rdn q11EdgeS001G016082P06AtanRatio = q11EdgeS001G016082P06AtanDown := by
  have hBridge1 : q11EdgeS001G016082P06AtanRatio = N3.frac (7757751418750000000) (109706039927561289081) := rfl
  have hInt2 : 0 < (109706039927561289081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77750850326 : Int) * 109706039927561289081 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45388237671550909594 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((77750850326 : Int)+1) * 109706039927561289081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64317802256010379486 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P06AtanRatio) = N3.frac (77750850326) 1099511627776 := root129_rdn_cert (77750850326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77750850326 : Int) * 549755813888 = (38875425163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P06AtanRatio) = q11EdgeS001G016082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P06AtanUp_exact : rup q11EdgeS001G016082P06AtanRatio = q11EdgeS001G016082P06AtanUp := by
  have hBridge1 : q11EdgeS001G016082P06AtanRatio = N3.frac (7757751418750000000) (109706039927561289081) := rfl
  have hInt2 : 0 < (109706039927561289081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77750850327 : Int)-1) * 109706039927561289081 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45388237671550909593 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (77750850327 : Int) * 109706039927561289081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64317802256010379487 rfl
  have hBridge5 : (rup q11EdgeS001G016082P06AtanRatio) = N3.frac (77750850327) 1099511627776 := root129_rup_cert (77750850327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P06AtanUp = N3.frac (77750850327) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77750850327 : Int) * 1099511627776 = (77750850327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P06AtanRatio) = q11EdgeS001G016082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P06AtanH0 : Rat := ((8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G016082P06AtanH1 : Rat := ((9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G016082P06AtanH2 : Rat := ((19063571870355192593359831246791695585837308138568827040524653346311095437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G016082P06AtanH3 : Rat := ((9008014600529570610543504432611611984937834840335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G016082P06AtanH4 : Rat := ((3310944315805794108252863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G016082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P06AtanP1 : Rat := ((1511298681604013576569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G016082P06AtanP2 : Rat := ((2284023705018029604514476811657675225811761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G016082P06AtanP3 : Rat := ((3451842014146062549557999144915243720042859760409627467954228009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G016082P06AtanP4 : Rat := ((5216764285084287113206005173636849564518007309086450285876504073794892822301405921121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G016082P06AtanP5 : Rat := ((7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G016082P06AtanP6 : Rat := ((11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G016082P06AtanH6_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 6 0 = q11EdgeS001G016082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P06AtanH5_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 5 1 = q11EdgeS001G016082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1511298681604013576569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH6)) = q11EdgeS001G016082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P06AtanDown ^ 2) 5 0 q11EdgeS001G016082P06AtanH6 q11EdgeS001G016082P06AtanH5 q11EdgeS001G016082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b02bc479f1f27897 : q11EdgeS001G016082P06AtanH4 = N3.frac (3310944315805794108252863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanH4_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 4 2 = q11EdgeS001G016082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH4 = N3.frac (3310944315805794108252863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b02bc479f1f27897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1511298681604013576569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1511298681604013576569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH5) = N3.frac (-1511298681604013576569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1511298681604013576569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310944315805794108252863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH5)) = N3.frac (3310944315805794108252863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310944315805794108252863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310944315805794108252863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH5)) = q11EdgeS001G016082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P06AtanDown ^ 2) 4 1 q11EdgeS001G016082P06AtanH5 q11EdgeS001G016082P06AtanH4 q11EdgeS001G016082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b488d9d868b2d3e3 : q11EdgeS001G016082P06AtanH3 = N3.frac (9008014600529570610543504432611611984937834840335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanH3_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 3 3 = q11EdgeS001G016082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH3 = N3.frac (9008014600529570610543504432611611984937834840335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b488d9d868b2d3e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P06AtanH4 = N3.frac (3310944315805794108252863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b02bc479f1f27897
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1511298681604013576569 : Int) * (3310944315805794108252863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5003825779341599405970781402912742740463967047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH4) = N3.frac (-5003825779341599405970781402912742740463967047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5003825779341599405970781402912742740463967047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9008014600529570610543504432611611984937834840335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH4)) = N3.frac (9008014600529570610543504432611611984937834840335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9008014600529570610543504432611611984937834840335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9008014600529570610543504432611611984937834840335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH4)) = q11EdgeS001G016082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P06AtanDown ^ 2) 3 2 q11EdgeS001G016082P06AtanH4 q11EdgeS001G016082P06AtanH3 q11EdgeS001G016082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9e47ad0d2e2a432b : q11EdgeS001G016082P06AtanH2 = N3.frac (19063571870355192593359831246791695585837308138568827040524653346311095437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanH2_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 2 4 = q11EdgeS001G016082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH2 = N3.frac (19063571870355192593359831246791695585837308138568827040524653346311095437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9e47ad0d2e2a432b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P06AtanH3 = N3.frac (9008014600529570610543504432611611984937834840335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b488d9d868b2d3e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1511298681604013576569 : Int) * (9008014600529570610543504432611611984937834840335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13613800589650045081862400688043793671433186457496898077172760412110615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH3) = N3.frac (-13613800589650045081862400688043793671433186457496898077172760412110615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13613800589650045081862400688043793671433186457496898077172760412110615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19063571870355192593359831246791695585837308138568827040524653346311095437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH3)) = N3.frac (19063571870355192593359831246791695585837308138568827040524653346311095437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19063571870355192593359831246791695585837308138568827040524653346311095437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19063571870355192593359831246791695585837308138568827040524653346311095437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH3)) = q11EdgeS001G016082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P06AtanDown ^ 2) 2 3 q11EdgeS001G016082P06AtanH3 q11EdgeS001G016082P06AtanH2 q11EdgeS001G016082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97e62e188fca3028 : q11EdgeS001G016082P06AtanH1 = N3.frac (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanH1_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 1 5 = q11EdgeS001G016082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH1 = N3.frac (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97e62e188fca3028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P06AtanH2 = N3.frac (19063571870355192593359831246791695585837308138568827040524653346311095437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9e47ad0d2e2a432b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1511298681604013576569 : Int) * (19063571870355192593359831246791695585837308138568827040524653346311095437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28810751034331161795439102984374965132382380627739115765394331223980650119527477514430666015653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH2) = N3.frac (-28810751034331161795439102984374965132382380627739115765394331223980650119527477514430666015653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28810751034331161795439102984374965132382380627739115765394331223980650119527477514430666015653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH2)) = N3.frac (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH2)) = q11EdgeS001G016082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P06AtanDown ^ 2) 1 4 q11EdgeS001G016082P06AtanH2 q11EdgeS001G016082P06AtanH1 q11EdgeS001G016082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69b9877e5898c1e4 : q11EdgeS001G016082P06AtanH0 = N3.frac (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanH0_exact : hsum (-q11EdgeS001G016082P06AtanDown ^ 2) 0 6 = q11EdgeS001G016082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge8 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (-1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P06AtanH0 = N3.frac (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69b9877e5898c1e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P06AtanH1 = N3.frac (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97e62e188fca3028
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1511298681604013576569 : Int) * (9608162008686962374010225235397783989422788413598565373644109797817674753304846879034480312155227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14520802576366377076859681469815832649347453529681738008251218408003167141076604677898611965449176587172681224978076163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH1) = N3.frac (-14520802576366377076859681469815832649347453529681738008251218408003167141076604677898611965449176587172681224978076163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14520802576366377076859681469815832649347453529681738008251218408003167141076604677898611965449176587172681224978076163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH1)) = N3.frac (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P06AtanDown ^ 2)) * q11EdgeS001G016082P06AtanH1)) = q11EdgeS001G016082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P06AtanDown ^ 2) 0 5 q11EdgeS001G016082P06AtanH1 q11EdgeS001G016082P06AtanH0 q11EdgeS001G016082P06AtanH1_exact hBridge33
theorem q11EdgeS001G016082P06AtanP0_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_66c62e41d2ab6c78 : q11EdgeS001G016082P06AtanP1 = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanP1_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP1 = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66c62e41d2ab6c78
  have hBridge2 : q11EdgeS001G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge10 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1511298681604013576569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06AtanP0 * (q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1511298681604013576569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1511298681604013576569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P06AtanP0 * (q11EdgeS001G016082P06AtanDown ^ 2)) = q11EdgeS001G016082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06AtanDown ^ 2) 0 q11EdgeS001G016082P06AtanP0 q11EdgeS001G016082P06AtanP1 q11EdgeS001G016082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb59e4ead478bbb2 : q11EdgeS001G016082P06AtanP2 = N3.frac (2284023705018029604514476811657675225811761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanP2_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP2 = N3.frac (2284023705018029604514476811657675225811761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bb59e4ead478bbb2
  have hBridge2 : q11EdgeS001G016082P06AtanP1 = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66c62e41d2ab6c78
  have hBridge3 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge10 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1511298681604013576569 : Int) * (1511298681604013576569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2284023705018029604514476811657675225811761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06AtanP1 * (q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (2284023705018029604514476811657675225811761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2284023705018029604514476811657675225811761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2284023705018029604514476811657675225811761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P06AtanP1 * (q11EdgeS001G016082P06AtanDown ^ 2)) = q11EdgeS001G016082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06AtanDown ^ 2) 1 q11EdgeS001G016082P06AtanP1 q11EdgeS001G016082P06AtanP2 q11EdgeS001G016082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6654ee54bbcb515 : q11EdgeS001G016082P06AtanP3 = N3.frac (3451842014146062549557999144915243720042859760409627467954228009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanP3_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP3 = N3.frac (3451842014146062549557999144915243720042859760409627467954228009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6654ee54bbcb515
  have hBridge2 : q11EdgeS001G016082P06AtanP2 = N3.frac (2284023705018029604514476811657675225811761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bb59e4ead478bbb2
  have hBridge3 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge10 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2284023705018029604514476811657675225811761 : Int) * (1511298681604013576569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3451842014146062549557999144915243720042859760409627467954228009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06AtanP2 * (q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (3451842014146062549557999144915243720042859760409627467954228009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3451842014146062549557999144915243720042859760409627467954228009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3451842014146062549557999144915243720042859760409627467954228009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P06AtanP2 * (q11EdgeS001G016082P06AtanDown ^ 2)) = q11EdgeS001G016082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06AtanDown ^ 2) 2 q11EdgeS001G016082P06AtanP2 q11EdgeS001G016082P06AtanP3 q11EdgeS001G016082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9af43e8285f1a3ea : q11EdgeS001G016082P06AtanP4 = N3.frac (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanP4_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP4 = N3.frac (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9af43e8285f1a3ea
  have hBridge2 : q11EdgeS001G016082P06AtanP3 = N3.frac (3451842014146062549557999144915243720042859760409627467954228009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6654ee54bbcb515
  have hBridge3 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge10 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3451842014146062549557999144915243720042859760409627467954228009 : Int) * (1511298681604013576569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06AtanP3 * (q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P06AtanP3 * (q11EdgeS001G016082P06AtanDown ^ 2)) = q11EdgeS001G016082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06AtanDown ^ 2) 3 q11EdgeS001G016082P06AtanP3 q11EdgeS001G016082P06AtanP4 q11EdgeS001G016082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_482e66c994372d92 : q11EdgeS001G016082P06AtanP5 = N3.frac (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanP5_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP5 = N3.frac (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_482e66c994372d92
  have hBridge2 : q11EdgeS001G016082P06AtanP4 = N3.frac (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9af43e8285f1a3ea
  have hBridge3 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge10 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5216764285084287113206005173636849564518007309086450285876504073794892822301405921121 : Int) * (1511298681604013576569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06AtanP4 * (q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P06AtanP4 * (q11EdgeS001G016082P06AtanDown ^ 2)) = q11EdgeS001G016082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06AtanDown ^ 2) 4 q11EdgeS001G016082P06AtanP4 q11EdgeS001G016082P06AtanP5 q11EdgeS001G016082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5eecfe7ece615e80 : q11EdgeS001G016082P06AtanP6 = N3.frac (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanP6_exact : (q11EdgeS001G016082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P06AtanP6 = N3.frac (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5eecfe7ece615e80
  have hBridge2 : q11EdgeS001G016082P06AtanP5 = N3.frac (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_482e66c994372d92
  have hBridge3 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38875425163 : Int) * (38875425163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1511298681604013576569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P06AtanDown ^ 2) = (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanDown) := pow_two q11EdgeS001G016082P06AtanDown
  have hBridge10 : (q11EdgeS001G016082P06AtanDown ^ 2) = N3.frac (1511298681604013576569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7884088986286787541964715899067782096868600221608643345383423824806027919535634075160056097534369107813849 : Int) * (1511298681604013576569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P06AtanP5 * (q11EdgeS001G016082P06AtanDown ^ 2)) = N3.frac (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P06AtanP5 * (q11EdgeS001G016082P06AtanDown ^ 2)) = q11EdgeS001G016082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P06AtanDown ^ 2) 5 q11EdgeS001G016082P06AtanP5 q11EdgeS001G016082P06AtanP6 q11EdgeS001G016082P06AtanP5_exact hBridge19
def q11EdgeS001G016082P06AtanSeries : QI := ⟨((1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Rat) / (45045 * 2 ^ 507)), ((1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G016082P06AtanShifted : QI := ⟨((1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Rat) / (45045 * 2 ^ 507)), ((1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G016082P06AtanPositive : QI := ⟨((540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G016082P06AtanValue : QI := ⟨((412371796321 : Rat) / 274877906944), ((824743592643 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_89453ed55f01dd75 : q11EdgeS001G016082P06AtanSeries.lo = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30a7cdf301b00861 : q11EdgeS001G016082P06AtanSeries.hi = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanSeries_exact : atser q11EdgeS001G016082P06AtanRatio = q11EdgeS001G016082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P06AtanRatio q11EdgeS001G016082P06AtanDown q11EdgeS001G016082P06AtanUp q11EdgeS001G016082P06AtanH0 q11EdgeS001G016082P06AtanP6 q11EdgeS001G016082P06AtanSeries
    q11EdgeS001G016082P06AtanDown_exact q11EdgeS001G016082P06AtanUp_exact q11EdgeS001G016082P06AtanH0_exact q11EdgeS001G016082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06AtanDown = N3.frac (38875425163) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082P06AtanUp = N3.frac (77750850327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P06AtanH0 = N3.frac (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69b9877e5898c1e4
  have hBridge7 : q11EdgeS001G016082P06AtanP6 = N3.frac (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5eecfe7ece615e80
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38875425163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38875425163 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38875425163 : Int) * (8723268091536073333038140251138031964765135527088735715075962326917528092906144820509329072717829715918105141905461439997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (339120755869296452573404196757814587229328879054890704551720864300289703848722944152550489909782174136951846280911261431585588444511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanH0) = N3.frac (339120755869296452573404196757814587229328879054890704551720864300289703848722944152550489909782174136951846280911261431585588444511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38875425163 : Int) * (11915213290623945886493851424772408439990839222521400021163858531342288054711232496637236127470353429404627774444797499160104081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) = N3.frac (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) / (13 : Rat)) = N3.frac (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((339120755869296452573404196757814587229328879054890704551720864300289703848722944152550489909782174136951846280911261431585588444511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanH0) - ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) / (13 : Rat))) = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((339120755869296452573404196757814587229328879054890704551720864300289703848722944152550489909782174136951846280911261431585588444511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (463208982580834177886153413523380688616133446600695790688742198495516209208115368498514522232633653245980010691299969053288181556206390203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1332408472647272393876151828571733479619821119783959002750453791951863794183268348938174737046434000141546507753734878868800479921596779752614999380383303187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanH0) + ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) / (13 : Rat))) = N3.frac (1332408472647272393876151828571733479619821119783959002750453791951863794183268348938174737046434000141546507753734878868800479921596779752614999380383303187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77750850327 : Int) * 549755813888 - (38875425163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G016082P06AtanUp - q11EdgeS001G016082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1332408472647272393876151828571733479619821119783959002750453791951863794183268348938174737046434000141546507753734878868800479921596779752614999380383303187 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanH0) + ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P06AtanUp - q11EdgeS001G016082P06AtanDown)) = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P06AtanSeries.lo = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89453ed55f01dd75
  have hBridge52 : q11EdgeS001G016082P06AtanSeries.hi = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30a7cdf301b00861
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanH0) - ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) / (13 : Rat))) = q11EdgeS001G016082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanH0) + ((q11EdgeS001G016082P06AtanDown * q11EdgeS001G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P06AtanUp - q11EdgeS001G016082P06AtanDown)) = q11EdgeS001G016082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e72a3ede3f7424c : q11EdgeS001G016082P06AtanShifted.lo = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1772be69f93c0684 : q11EdgeS001G016082P06AtanShifted.hi = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanShifted_exact : atanS q11EdgeS001G016082P06AtanReduced = q11EdgeS001G016082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P06AtanReduced q11EdgeS001G016082P06AtanRatio q11EdgeS001G016082P06AtanIndex q11EdgeS001G016082P06AtanSeries q11EdgeS001G016082P06AtanShifted
    q11EdgeS001G016082P06AtanIndex_exact q11EdgeS001G016082P06AtanRatio_exact q11EdgeS001G016082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06AtanSeries.lo = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89453ed55f01dd75
  have hBridge5 : q11EdgeS001G016082P06AtanSeries.hi = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30a7cdf301b00861
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P06AtanSeries.lo) = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P06AtanSeries.hi) = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P06AtanShifted.lo = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e72a3ede3f7424c
  have hBridge17 : q11EdgeS001G016082P06AtanShifted.hi = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1772be69f93c0684
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P06AtanSeries.lo) = q11EdgeS001G016082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P06AtanSeries.hi) = q11EdgeS001G016082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9316a23f03582cd3 : q11EdgeS001G016082P06AtanPositive.lo = N3.frac (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a64eaa0147c8fe2d : q11EdgeS001G016082P06AtanPositive.hi = N3.frac (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P06AtanPositive_exact : atanP q11EdgeS001G016082P06AtanMagnitude = q11EdgeS001G016082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P06AtanMagnitude q11EdgeS001G016082P06AtanReduced q11EdgeS001G016082P06AtanShifted q11EdgeS001G016082P06AtanPositive
    q11EdgeS001G016082P06AtanReduced_exact q11EdgeS001G016082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06AtanMagnitude = N3.frac (109706039927561289081) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (109706039927561289081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101948288508811289080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P06AtanShifted.lo = N3.frac (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e72a3ede3f7424c
  have hBridge24 : q11EdgeS001G016082P06AtanShifted.hi = N3.frac (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1772be69f93c0684
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1332408472664437819101857867397732508820997044618241913313972300922866079979938865292561497588221010445806150800719059058298009380620883031969679655239484947 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P06AtanShifted.hi) = N3.frac (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1332408472647269183837902543390880728576665402755786892945668849130034321199832775010844924806930305435907435602517884227326389212811240465516814870099196397 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P06AtanShifted.lo) = N3.frac (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P06AtanPositive.lo = N3.frac (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9316a23f03582cd3
  have hBridge46 : q11EdgeS001G016082P06AtanPositive.hi = N3.frac (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a64eaa0147c8fe2d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P06AtanShifted.hi) = q11EdgeS001G016082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P06AtanShifted.lo) = q11EdgeS001G016082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P06AtanValue_exact : atanI q11EdgeS001G016082P06AtanArgument = q11EdgeS001G016082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P06AtanArgument q11EdgeS001G016082P06AtanMagnitude q11EdgeS001G016082P06AtanPositive q11EdgeS001G016082P06AtanValue
    q11EdgeS001G016082P06AtanMagnitude_exact q11EdgeS001G016082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06AtanArgument = N3.frac (109706039927561289081) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (109706039927561289081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109706039927561289081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P06AtanPositive.lo = N3.frac (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9316a23f03582cd3
  have hBridge10 : q11EdgeS001G016082P06AtanPositive.hi = N3.frac (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a64eaa0147c8fe2d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1649487185284 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255304486149076233083227277713571373454320945433422114595061203796965364791427732831296644660979372150841328780046334856437371604186835556476884702424145742201263275114496 rfl
  have hInt13 : (540049532695102658295889701390647459336255587715427857986114293617593457744149765969208795842507072438376239518671663318382175186306690198690855950877907630093778557913721 : Int) * 1099511627776 < ((1649487185284 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104680572280322474276987883159473557726339799107617566660492652833626302344921303606000477675007817201848345747604894144075790800865428921275028201051054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P06AtanPositive.lo) = N3.frac (1649487185284) 1099511627776 := root129_rdn_cert (1649487185284 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1649487185286 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255371807509460670082917576782834573790549597466836602489627662922055253841585310063636636208491760238540966988907856655974718076157977654052547742484287210190240871350271 rfl
  have hInt17 : (540049532695430124027669243305849944897370240062884952384760201630170477721398186693587122158788997388360170717475492522877473614025544079412203516159781511801080602899847 : Int) * 1099511627776 ≤ (1649487185286 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104613250919938037277297584090210357390111147074203078765926193708536413294763726373660486127495429114148707538743372344538444328894286823699365160990912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G016082P06AtanPositive.hi) = N3.frac (1649487185286) 1099511627776 := root129_rup_cert (1649487185286 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P06AtanValue.lo = N3.frac (412371796321) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G016082P06AtanValue.hi = N3.frac (824743592643) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649487185284 : Int) * 274877906944 = (412371796321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P06AtanPositive.lo) = q11EdgeS001G016082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649487185286 : Int) * 549755813888 = (824743592643 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P06AtanPositive.hi) = q11EdgeS001G016082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P06 : EV := ⟨⟨((-853456598681 : Rat) / 1099511627776), ((-853456598679 : Rat) / 1099511627776)⟩, ⟨((373954694407 : Rat) / 1099511627776), ((46744336801 : Rat) / 137438953472)⟩, ⟨((412371796321 : Rat) / 274877906944), ((824743592643 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G016082P06AtU_exact : edge q11EdgeS001G016082P06U q11EdgeS001G016082Y = q11EdgeS001G016082P06 := by
  refine q11Edge082_exact q11EdgeS001G016082P06U q11EdgeS001G016082Y q11EdgeS001G016082P06LogArgument q11EdgeS001G016082P06AtanArgument q11EdgeS001G016082P06LogValue q11EdgeS001G016082P06AtanValue q11EdgeS001G016082P06
    q11EdgeS001G016082P06LogArgument_exact q11EdgeS001G016082P06AtanArgument_exact q11EdgeS001G016082P06LogValue_exact q11EdgeS001G016082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P06U = N3.frac (109706039927561289081) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (109706039927561289081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109706039927561289081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P06LogValue.lo = N3.frac (373954694407) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G016082P06LogValue.hi = N3.frac (46744336801) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373954694407 : Int) * (1099511627776 : Int) = (373954694407 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) = N3.frac (373954694407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46744336801 : Int) * (137438953472 : Int) = (46744336801 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) = N3.frac (46744336801) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P06AtanValue.lo = N3.frac (412371796321) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G016082P06AtanValue.hi = N3.frac (824743592643) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373954694407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725556933369 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) - (1 : Rat)) = N3.frac (-725556933369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109706039927561289081 : Int) * (-725556933369 : Int) * (86060860060389704326677790720000 : Int) = (-79597977901898439808406864243889 : Int) * 78271896254945845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) - (1 : Rat))) = N3.frac (-79597977901898439808406864243889) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268940187688717826020868096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (412371796321 : Int) * (268940187688717826020868096 : Int) = (39988473599521547255234375 : Int) * 15654379250989169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.lo) = N3.frac (39988473599521547255234375) (268940187688717826020868096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268940187688717826020868096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79597977901898439808406864243889 : Int) * 268940187688717826020868096 + (39988473599521547255234375 : Int) * 86060860060389704326677790720000) * (86060860060389704326677790720000 : Int) = (-66801666350051544686731864243889 : Int) * 86060860060389704326677790720000 * 268940187688717826020868096 := rfl
  have hBridge57 : ((q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.lo)) = N3.frac (-66801666350051544686731864243889) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46744336801 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90694616671 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90694616671) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10757607507548713040834723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109706039927561289081 : Int) * (-90694616671 : Int) * (10757607507548713040834723840000 : Int) = (-9949747237723591721059912869351 : Int) * 78271896254945845000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9949747237723591721059912869351) (10757607507548713040834723840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537880375377435652041736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (824743592643 : Int) * (537880375377435652041736192 : Int) = (79976947199140066403203125 : Int) * 15654379250989169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.hi) = N3.frac (79976947199140066403203125) (537880375377435652041736192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10757607507548713040834723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537880375377435652041736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10757607507548713040834723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9949747237723591721059912869351 : Int) * 537880375377435652041736192 + (79976947199140066403203125 : Int) * 10757607507548713040834723840000) * (10757607507548713040834723840000 : Int) = (-8350208293740790392995850369351 : Int) * 10757607507548713040834723840000 * 537880375377435652041736192 := rfl
  have hBridge77 : ((q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.hi)) = N3.frac (-8350208293740790392995850369351) (10757607507548713040834723840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86060860060389704326677790720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-853456598681 : Int) * 86060860060389704326677790720000 ≤ (-66801666350051544686731864243889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7298789985940512069300189659136 rfl
  have hInt80 : (-66801666350051544686731864243889 : Int) * 1099511627776 < ((-853456598681 : Int)+1) * 86060860060389704326677790720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78762070074449192257377601060863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.lo))) = N3.frac (-853456598681) 1099511627776 := root129_rdn_cert (-853456598681 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10757607507548713040834723840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-853456598679 : Int)-1) * 10757607507548713040834723840000 < (-8350208293740790392995850369351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7365059030473167705059700506623 rfl
  have hInt84 : (-8350208293740790392995850369351 : Int) * 1099511627776 ≤ (-853456598679 : Int) * 10757607507548713040834723840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3392548477075545335775023333376 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.hi))) = N3.frac (-853456598679) 1099511627776 := root129_rup_cert (-853456598679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P06.g.lo = N3.frac (-853456598681) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-853456598681 : Int) * 1099511627776 = (-853456598681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.lo))) = q11EdgeS001G016082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P06.g.hi = N3.frac (-853456598679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-853456598679 : Int) * 1099511627776 = (-853456598679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P06AtanValue.hi))) = q11EdgeS001G016082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P06.l.lo = N3.frac (373954694407) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373954694407 : Int) * 1099511627776 = (373954694407 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.lo) = q11EdgeS001G016082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P06.l.hi = N3.frac (46744336801) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46744336801 : Int) * 137438953472 = (46744336801 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P06LogValue.hi) = q11EdgeS001G016082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P06.a.lo = N3.frac (412371796321) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412371796321 : Int) * 274877906944 = (412371796321 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G016082P06AtanValue.lo = q11EdgeS001G016082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P06.a.hi = N3.frac (824743592643) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824743592643 : Int) * 549755813888 = (824743592643 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G016082P06AtanValue.hi = q11EdgeS001G016082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P06_exact : edge (q11EdgeS001G016082X - pinnedEdge 6) q11EdgeS001G016082Y = q11EdgeS001G016082P06 := by
  rw [q11EdgeS001G016082P06U_exact]
  exact q11EdgeS001G016082P06AtU_exact

end Li2Lean.P0.Q11Data
end
