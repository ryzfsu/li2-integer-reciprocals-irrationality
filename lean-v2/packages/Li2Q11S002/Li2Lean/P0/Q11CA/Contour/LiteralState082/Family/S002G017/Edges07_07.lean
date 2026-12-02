/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082P07U : Rat := ((49775080094676116483 : Rat) / 39281765531151100625)
def q11EdgeS002G017082P07LogArgument : Rat := ((2522474628584136880664014468552584289289 : Rat) / 1543057103244330710606697945148875390625)
def q11EdgeS002G017082P07AtanArgument : Rat := ((49775080094676116483 : Rat) / 6701942267187500000)
theorem q11EdgeS002G017082P07U_exact : q11EdgeS002G017082X - pinnedEdge 7 = q11EdgeS002G017082P07U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (36 : Int) * 314254124249208805000) * (39281765531151100625 : Int) = (49775080094676116483 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 7) = N3.frac (49775080094676116483) (39281765531151100625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P07U = N3.frac (49775080094676116483) (39281765531151100625) := rfl
  have hInt9 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49775080094676116483 : Int) * 39281765531151100625 = (49775080094676116483 : Int) * 39281765531151100625 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 7) = q11EdgeS002G017082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P07LogArgument_exact : q11EdgeS002G017082P07U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P07LogArgument := by
  have hBridge1 : q11EdgeS002G017082P07U = N3.frac (49775080094676116483) (39281765531151100625) := rfl
  have hInt2 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49775080094676116483 : Int) * (49775080094676116483 : Int) * (1543057103244330710606697945148875390625 : Int) = (2477558598431422553024854312302584289289 : Int) * 39281765531151100625 * 39281765531151100625 := rfl
  have hBridge6 : (q11EdgeS002G017082P07U * q11EdgeS002G017082P07U) = N3.frac (2477558598431422553024854312302584289289) (1543057103244330710606697945148875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07U ^ 2) = (q11EdgeS002G017082P07U * q11EdgeS002G017082P07U) := pow_two q11EdgeS002G017082P07U
  have hBridge8 : (q11EdgeS002G017082P07U ^ 2) = N3.frac (2477558598431422553024854312302584289289) (1543057103244330710606697945148875390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2477558598431422553024854312302584289289 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 1543057103244330710606697945148875390625) * (1543057103244330710606697945148875390625 : Int) = (2522474628584136880664014468552584289289 : Int) * 1543057103244330710606697945148875390625 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P07U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P07LogArgument = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := rfl
  have hInt23 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2522474628584136880664014468552584289289 : Int) * 1543057103244330710606697945148875390625 = (2522474628584136880664014468552584289289 : Int) * 1543057103244330710606697945148875390625 := rfl
  have hBridge26 : ((q11EdgeS002G017082P07U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P07AtanArgument_exact : q11EdgeS002G017082P07U / q11EdgeS002G017082Y = q11EdgeS002G017082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P07U = N3.frac (49775080094676116483) (39281765531151100625) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6701942267187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49775080094676116483 : Int) * 62850824849841761 * (6701942267187500000 : Int) = (49775080094676116483 : Int) * 39281765531151100625 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P07U / q11EdgeS002G017082Y) = N3.frac (49775080094676116483) (6701942267187500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P07AtanArgument = N3.frac (49775080094676116483) (6701942267187500000) := rfl
  have hInt10 : (6701942267187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6701942267187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49775080094676116483 : Int) * 6701942267187500000 = (49775080094676116483 : Int) * 6701942267187500000 := rfl
  have hBridge13 : (q11EdgeS002G017082P07U / q11EdgeS002G017082Y) = q11EdgeS002G017082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P07LogK : Int := 1
def q11EdgeS002G017082P07LogDown : Rat := ((898699788577 : Rat) / 1099511627776)
def q11EdgeS002G017082P07LogUp : Rat := ((449349894289 : Rat) / 549755813888)
def q11EdgeS002G017082P07LogY : Rat := ((-200811839199 : Rat) / 1998211416353)
theorem q11EdgeS002G017082P07LogK_exact : logRed q11EdgeS002G017082P07LogArgument = q11EdgeS002G017082P07LogK := by
  have hBridge1 : q11EdgeS002G017082P07LogArgument = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := rfl
  have hInt2 : (1543057103244330710606697945148875390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-267851329987360978291693861408071511141 : Int) * 2522474628584136880664014468552584289289 + (437863370516270518299604975107997955790 : Int) * 1543057103244330710606697945148875390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P07LogArgument.num = (2522474628584136880664014468552584289289 : Int) ∧ q11EdgeS002G017082P07LogArgument.den = (1543057103244330710606697945148875390625 : Nat) := N3.canonical hInt2 (-267851329987360978291693861408071511141) (437863370516270518299604975107997955790) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2522474628584136880664014468552584289289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2522474628584136880664014468552584289289 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2522474628584136880664014468552584289289 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1543057103244330710606697945148875390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1543057103244330710606697945148875390625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1543057103244330710606697945148875390625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2522474628584136880664014468552584289289 : Int) * 1 * (1543057103244330710606697945148875390625 : Int) = (2522474628584136880664014468552584289289 : Int) * 1543057103244330710606697945148875390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P07LogArgument / pow2z (0 : Int)) = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1543057103244330710606697945148875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543057103244330710606697945148875390624 rfl
  have hInt41 : (4 : Int) * 1543057103244330710606697945148875390625 < (2522474628584136880664014468552584289289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395195472775087799565251625062251305366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2522474628584136880664014468552584289289 : Int) - (Nat.log2 1543057103244330710606697945148875390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G017082P07LogDown_exact : rdn (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK) = q11EdgeS002G017082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogArgument = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := rfl
  have hInt10 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3086114206488661421213395890297750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2522474628584136880664014468552584289289 : Int) * 1 * (3086114206488661421213395890297750781250 : Int) = (2522474628584136880664014468552584289289 : Int) * 1543057103244330710606697945148875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK) = N3.frac (2522474628584136880664014468552584289289) (3086114206488661421213395890297750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3086114206488661421213395890297750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898699788577 : Int) * 3086114206488661421213395890297750781250 ≤ (2522474628584136880664014468552584289289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2369219038670378654278201879580895910014 rfl
  have hInt18 : (2522474628584136880664014468552584289289 : Int) * 1099511627776 < ((898699788577 : Int)+1) * 3086114206488661421213395890297750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716895167818282766935194010716854871235 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK)) = N3.frac (898699788577) 1099511627776 := root129_rdn_cert (898699788577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P07LogDown = N3.frac (898699788577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898699788577 : Int) * 1099511627776 = (898699788577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK)) = q11EdgeS002G017082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P07LogUp_exact : rup (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK) = q11EdgeS002G017082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogArgument = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := rfl
  have hInt10 : (1543057103244330710606697945148875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3086114206488661421213395890297750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2522474628584136880664014468552584289289 : Int) * 1 * (3086114206488661421213395890297750781250 : Int) = (2522474628584136880664014468552584289289 : Int) * 1543057103244330710606697945148875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK) = N3.frac (2522474628584136880664014468552584289289) (3086114206488661421213395890297750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3086114206488661421213395890297750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898699788578 : Int)-1) * 3086114206488661421213395890297750781250 < (2522474628584136880664014468552584289289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2369219038670378654278201879580895910013 rfl
  have hInt18 : (2522474628584136880664014468552584289289 : Int) * 1099511627776 ≤ (898699788578 : Int) * 3086114206488661421213395890297750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716895167818282766935194010716854871236 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK)) = N3.frac (898699788578) 1099511627776 := root129_rup_cert (898699788578 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P07LogUp = N3.frac (449349894289) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898699788578 : Int) * 549755813888 = (449349894289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P07LogArgument / pow2z q11EdgeS002G017082P07LogK)) = q11EdgeS002G017082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P07LogY_exact : logCoordinate q11EdgeS002G017082P07LogDown = q11EdgeS002G017082P07LogY := by
  have hBridge1 : q11EdgeS002G017082P07LogDown = N3.frac (898699788577) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898699788577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200811839199 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P07LogDown - (1 : Rat)) = N3.frac (-200811839199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898699788577 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998211416353 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P07LogDown + (1 : Rat)) = N3.frac (1998211416353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200811839199 : Int) * 1099511627776 * (1998211416353 : Int) = (-200811839199 : Int) * 1099511627776 * (1998211416353 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P07LogDown - (1 : Rat)) / (q11EdgeS002G017082P07LogDown + (1 : Rat))) = N3.frac (-200811839199) (1998211416353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P07LogDown = ((q11EdgeS002G017082P07LogDown - (1 : Rat)) / (q11EdgeS002G017082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P07LogDown = N3.frac (-200811839199) (1998211416353) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt23 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200811839199 : Int) * 1998211416353 = (-200811839199 : Int) * 1998211416353 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P07LogDown = q11EdgeS002G017082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P07LogH0 : Rat := ((392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068 : Rat) / 390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865)
def q11EdgeS002G017082P07LogH1 : Rat := ((98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209 : Rat) / 293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955)
def q11EdgeS002G017082P07LogH2 : Rat := ((4937256251839885661619609637123557775788286094467291052886620216852862528608 : Rat) / 24508083135098296103180822077077789887718544119836898036177733937336178713665)
def q11EdgeS002G017082P07LogH3 : Rat := ((176760202994378157600179456749487745539436233877175 : Rat) / 1227598838180133380815616422077058376071726323077837)
def q11EdgeS002G017082P07LogH4 : Rat := ((44284266061740450770681108 : Rat) / 395292037579902769266240291)
def q11EdgeS002G017082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P07LogP1 : Rat := ((40325394762485032961601 : Rat) / 3992848864443462315820609)
def q11EdgeS002G017082P07LogP2 : Rat := ((1626137462750255327942519882041763437140483201 : Rat) / 15942842054287446504098914572429329559373069130881)
def q11EdgeS002G017082P07LogP3 : Rat := ((65574635123469846585103975648698675081589499226439278927673218564801 : Rat) / 63657358792463106761508628771630623084983231480095839055007101135938126529)
def q11EdgeS002G017082P07LogP4 : Rat := ((2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401 : Rat) / 254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161)
def q11EdgeS002G017082P07LogP5 : Rat := ((106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001 : Rat) / 1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049)
def q11EdgeS002G017082P07LogP6 : Rat := ((4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601 : Rat) / 4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841)
theorem q11EdgeS002G017082P07LogH6_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 6 0 = q11EdgeS002G017082P07LogH6 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P07LogH5_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 5 1 = q11EdgeS002G017082P07LogH5 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40325394762485032961601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3992848864443462315820609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH6)) = q11EdgeS002G017082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 5 0 q11EdgeS002G017082P07LogH6 q11EdgeS002G017082P07LogH5 q11EdgeS002G017082P07LogH6_exact hBridge32
theorem q11EdgeS002G017082P07LogH4_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 4 2 = q11EdgeS002G017082P07LogH4 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH4 = N3.frac (44284266061740450770681108) (395292037579902769266240291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43921337508878085474026699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40325394762485032961601 : Int) * (1 : Int) * (43921337508878085474026699 : Int) = (40325394762485032961601 : Int) * 3992848864443462315820609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH5) = N3.frac (40325394762485032961601) (43921337508878085474026699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43921337508878085474026699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395292037579902769266240291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43921337508878085474026699 + (40325394762485032961601 : Int) * 9) * (395292037579902769266240291 : Int) = (44284266061740450770681108 : Int) * 9 * 43921337508878085474026699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH5)) = N3.frac (44284266061740450770681108) (395292037579902769266240291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395292037579902769266240291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395292037579902769266240291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44284266061740450770681108 : Int) * 395292037579902769266240291 = (44284266061740450770681108 : Int) * 395292037579902769266240291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH5)) = q11EdgeS002G017082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 4 1 q11EdgeS002G017082P07LogH5 q11EdgeS002G017082P07LogH4 q11EdgeS002G017082P07LogH5_exact hBridge32
theorem q11EdgeS002G017082P07LogH3_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 3 3 = q11EdgeS002G017082P07LogH3 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH3 = N3.frac (176760202994378157600179456749487745539436233877175) (1227598838180133380815616422077058376071726323077837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P07LogH4 = N3.frac (44284266061740450770681108) (395292037579902769266240291) := rfl
  have hInt19 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395292037579902769266240291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175371262597161911545088060296722625153103760439691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40325394762485032961601 : Int) * (44284266061740450770681108 : Int) * (175371262597161911545088060296722625153103760439691 : Int) = (198420056745178007870199493252160055190353348212 : Int) * 3992848864443462315820609 * 395292037579902769266240291 := rfl
  have hBridge23 : ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH4) = N3.frac (198420056745178007870199493252160055190353348212) (175371262597161911545088060296722625153103760439691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175371262597161911545088060296722625153103760439691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1227598838180133380815616422077058376071726323077837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175371262597161911545088060296722625153103760439691 + (198420056745178007870199493252160055190353348212 : Int) * 7) * (1227598838180133380815616422077058376071726323077837 : Int) = (176760202994378157600179456749487745539436233877175 : Int) * 7 * 175371262597161911545088060296722625153103760439691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH4)) = N3.frac (176760202994378157600179456749487745539436233877175) (1227598838180133380815616422077058376071726323077837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227598838180133380815616422077058376071726323077837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227598838180133380815616422077058376071726323077837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176760202994378157600179456749487745539436233877175 : Int) * 1227598838180133380815616422077058376071726323077837 = (176760202994378157600179456749487745539436233877175 : Int) * 1227598838180133380815616422077058376071726323077837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH4)) = q11EdgeS002G017082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 3 2 q11EdgeS002G017082P07LogH4 q11EdgeS002G017082P07LogH3 q11EdgeS002G017082P07LogH4_exact hBridge32
theorem q11EdgeS002G017082P07LogH2_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 2 4 = q11EdgeS002G017082P07LogH2 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH2 = N3.frac (4937256251839885661619609637123557775788286094467291052886620216852862528608) (24508083135098296103180822077077789887718544119836898036177733937336178713665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P07LogH3 = N3.frac (176760202994378157600179456749487745539436233877175) (1227598838180133380815616422077058376071726323077837) := rfl
  have hInt19 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1227598838180133380815616422077058376071726323077837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4901616627019659220636164415415557977543708823967379607235546787467235742733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40325394762485032961601 : Int) * (176760202994378157600179456749487745539436233877175 : Int) * (4901616627019659220636164415415557977543708823967379607235546787467235742733 : Int) = (7127924964045288196689044341599959648915454099982289130214685877125357175 : Int) * 3992848864443462315820609 * 1227598838180133380815616422077058376071726323077837 := rfl
  have hBridge23 : ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH3) = N3.frac (7127924964045288196689044341599959648915454099982289130214685877125357175) (4901616627019659220636164415415557977543708823967379607235546787467235742733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4901616627019659220636164415415557977543708823967379607235546787467235742733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24508083135098296103180822077077789887718544119836898036177733937336178713665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4901616627019659220636164415415557977543708823967379607235546787467235742733 + (7127924964045288196689044341599959648915454099982289130214685877125357175 : Int) * 5) * (24508083135098296103180822077077789887718544119836898036177733937336178713665 : Int) = (4937256251839885661619609637123557775788286094467291052886620216852862528608 : Int) * 5 * 4901616627019659220636164415415557977543708823967379607235546787467235742733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH3)) = N3.frac (4937256251839885661619609637123557775788286094467291052886620216852862528608) (24508083135098296103180822077077789887718544119836898036177733937336178713665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24508083135098296103180822077077789887718544119836898036177733937336178713665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24508083135098296103180822077077789887718544119836898036177733937336178713665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4937256251839885661619609637123557775788286094467291052886620216852862528608 : Int) * 24508083135098296103180822077077789887718544119836898036177733937336178713665 = (4937256251839885661619609637123557775788286094467291052886620216852862528608 : Int) * 24508083135098296103180822077077789887718544119836898036177733937336178713665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH3)) = q11EdgeS002G017082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 2 3 q11EdgeS002G017082P07LogH3 q11EdgeS002G017082P07LogH2 q11EdgeS002G017082P07LogH3_exact hBridge32
theorem q11EdgeS002G017082P07LogH1_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 1 5 = q11EdgeS002G017082P07LogH1 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH1 = N3.frac (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209) (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P07LogH2 = N3.frac (4937256251839885661619609637123557775788286094467291052886620216852862528608) (24508083135098296103180822077077789887718544119836898036177733937336178713665) := rfl
  have hInt19 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24508083135098296103180822077077789887718544119836898036177733937336178713665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97857071915663201427335873952928097681646812803164621914819430850964577066833217340759107312516921985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40325394762485032961601 : Int) * (4937256251839885661619609637123557775788286094467291052886620216852862528608 : Int) * (97857071915663201427335873952928097681646812803164621914819430850964577066833217340759107312516921985 : Int) = (199096807398990610143767263345059612079168882637545160541166935712366973659682583115201255827981408 : Int) * 3992848864443462315820609 * 24508083135098296103180822077077789887718544119836898036177733937336178713665 := rfl
  have hBridge23 : ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH2) = N3.frac (199096807398990610143767263345059612079168882637545160541166935712366973659682583115201255827981408) (97857071915663201427335873952928097681646812803164621914819430850964577066833217340759107312516921985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97857071915663201427335873952928097681646812803164621914819430850964577066833217340759107312516921985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97857071915663201427335873952928097681646812803164621914819430850964577066833217340759107312516921985 + (199096807398990610143767263345059612079168882637545160541166935712366973659682583115201255827981408 : Int) * 3) * (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 : Int) = (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209 : Int) * 3 * 97857071915663201427335873952928097681646812803164621914819430850964577066833217340759107312516921985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH2)) = N3.frac (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209) (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209 : Int) * 293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 = (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209 : Int) * 293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH2)) = q11EdgeS002G017082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 1 4 q11EdgeS002G017082P07LogH2 q11EdgeS002G017082P07LogH1 q11EdgeS002G017082P07LogH2_exact hBridge32
theorem q11EdgeS002G017082P07LogH0_exact : hsum (q11EdgeS002G017082P07LogY ^ 2) 0 6 = q11EdgeS002G017082P07LogH0 := by
  have hBridge1 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt2 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge6 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge8 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P07LogH0 = N3.frac (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068) (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P07LogH1 = N3.frac (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209) (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955) := rfl
  have hInt19 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40325394762485032961601 : Int) * (98454362337860173257767175742963276517884319451077257396442931658101677987812265090104711080000866209 : Int) * (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) = (1323403675787650105308149072841688854293261620153219226925973308834130226032682437647960062512145294771402218878998878480203 : Int) * 3992848864443462315820609 * 293571215746989604282007621858784293044940438409493865744458292552893731200499652022277321937550765955 := rfl
  have hBridge23 : ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH1) = N3.frac (1323403675787650105308149072841688854293261620153219226925973308834130226032682437647960062512145294771402218878998878480203) (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 + (1323403675787650105308149072841688854293261620153219226925973308834130226032682437647960062512145294771402218878998878480203 : Int) * 1) * (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) = (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068 : Int) * 1 * 390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH1)) = N3.frac (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068) (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068 : Int) * 390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 = (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068 : Int) * 390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P07LogY ^ 2) * q11EdgeS002G017082P07LogH1)) = q11EdgeS002G017082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 0 5 q11EdgeS002G017082P07LogH1 q11EdgeS002G017082P07LogH0 q11EdgeS002G017082P07LogH1_exact hBridge32
theorem q11EdgeS002G017082P07LogP0_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P07LogP0 := by
  have hBridge1 : q11EdgeS002G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P07LogP1_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P07LogP1 := by
  have hBridge1 : q11EdgeS002G017082P07LogP1 = N3.frac (40325394762485032961601) (3992848864443462315820609) := rfl
  have hBridge2 : q11EdgeS002G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt4 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge8 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge10 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40325394762485032961601 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1 * 3992848864443462315820609 := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogP0 * (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40325394762485032961601 : Int) * 3992848864443462315820609 = (40325394762485032961601 : Int) * 3992848864443462315820609 := rfl
  have hBridge19 : (q11EdgeS002G017082P07LogP0 * (q11EdgeS002G017082P07LogY ^ 2)) = q11EdgeS002G017082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 0 q11EdgeS002G017082P07LogP0 q11EdgeS002G017082P07LogP1 q11EdgeS002G017082P07LogP0_exact hBridge19
theorem q11EdgeS002G017082P07LogP2_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P07LogP2 := by
  have hBridge1 : q11EdgeS002G017082P07LogP2 = N3.frac (1626137462750255327942519882041763437140483201) (15942842054287446504098914572429329559373069130881) := rfl
  have hBridge2 : q11EdgeS002G017082P07LogP1 = N3.frac (40325394762485032961601) (3992848864443462315820609) := rfl
  have hBridge3 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt4 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge8 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge10 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge9.trans hBridge8
  have hInt11 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15942842054287446504098914572429329559373069130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40325394762485032961601 : Int) * (40325394762485032961601 : Int) * (15942842054287446504098914572429329559373069130881 : Int) = (1626137462750255327942519882041763437140483201 : Int) * 3992848864443462315820609 * 3992848864443462315820609 := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogP1 * (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (1626137462750255327942519882041763437140483201) (15942842054287446504098914572429329559373069130881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15942842054287446504098914572429329559373069130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15942842054287446504098914572429329559373069130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1626137462750255327942519882041763437140483201 : Int) * 15942842054287446504098914572429329559373069130881 = (1626137462750255327942519882041763437140483201 : Int) * 15942842054287446504098914572429329559373069130881 := rfl
  have hBridge19 : (q11EdgeS002G017082P07LogP1 * (q11EdgeS002G017082P07LogY ^ 2)) = q11EdgeS002G017082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 1 q11EdgeS002G017082P07LogP1 q11EdgeS002G017082P07LogP2 q11EdgeS002G017082P07LogP1_exact hBridge19
theorem q11EdgeS002G017082P07LogP3_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P07LogP3 := by
  have hBridge1 : q11EdgeS002G017082P07LogP3 = N3.frac (65574635123469846585103975648698675081589499226439278927673218564801) (63657358792463106761508628771630623084983231480095839055007101135938126529) := rfl
  have hBridge2 : q11EdgeS002G017082P07LogP2 = N3.frac (1626137462750255327942519882041763437140483201) (15942842054287446504098914572429329559373069130881) := rfl
  have hBridge3 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt4 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge8 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge10 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge9.trans hBridge8
  have hInt11 : (15942842054287446504098914572429329559373069130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63657358792463106761508628771630623084983231480095839055007101135938126529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1626137462750255327942519882041763437140483201 : Int) * (40325394762485032961601 : Int) * (63657358792463106761508628771630623084983231480095839055007101135938126529 : Int) = (65574635123469846585103975648698675081589499226439278927673218564801 : Int) * 15942842054287446504098914572429329559373069130881 * 3992848864443462315820609 := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogP2 * (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (65574635123469846585103975648698675081589499226439278927673218564801) (63657358792463106761508628771630623084983231480095839055007101135938126529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63657358792463106761508628771630623084983231480095839055007101135938126529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63657358792463106761508628771630623084983231480095839055007101135938126529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65574635123469846585103975648698675081589499226439278927673218564801 : Int) * 63657358792463106761508628771630623084983231480095839055007101135938126529 = (65574635123469846585103975648698675081589499226439278927673218564801 : Int) * 63657358792463106761508628771630623084983231480095839055007101135938126529 := rfl
  have hBridge19 : (q11EdgeS002G017082P07LogP2 * (q11EdgeS002G017082P07LogY ^ 2)) = q11EdgeS002G017082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 2 q11EdgeS002G017082P07LogP2 q11EdgeS002G017082P07LogP3 q11EdgeS002G017082P07LogP2_exact hBridge19
theorem q11EdgeS002G017082P07LogP4_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P07LogP4 := by
  have hBridge1 : q11EdgeS002G017082P07LogP4 = N3.frac (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401) (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161) := rfl
  have hBridge2 : q11EdgeS002G017082P07LogP3 = N3.frac (65574635123469846585103975648698675081589499226439278927673218564801) (63657358792463106761508628771630623084983231480095839055007101135938126529) := rfl
  have hBridge3 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt4 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge8 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge10 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge9.trans hBridge8
  have hInt11 : (63657358792463106761508628771630623084983231480095839055007101135938126529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65574635123469846585103975648698675081589499226439278927673218564801 : Int) * (40325394762485032961601 : Int) * (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 : Int) = (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401 : Int) * 63657358792463106761508628771630623084983231480095839055007101135938126529 * 3992848864443462315820609 := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogP3 * (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401) (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401 : Int) * 254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 = (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401 : Int) * 254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 := rfl
  have hBridge19 : (q11EdgeS002G017082P07LogP3 * (q11EdgeS002G017082P07LogY ^ 2)) = q11EdgeS002G017082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 3 q11EdgeS002G017082P07LogP3 q11EdgeS002G017082P07LogP4 q11EdgeS002G017082P07LogP3_exact hBridge19
theorem q11EdgeS002G017082P07LogP5_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P07LogP5 := by
  have hBridge1 : q11EdgeS002G017082P07LogP5 = N3.frac (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001) (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049) := rfl
  have hBridge2 : q11EdgeS002G017082P07LogP4 = N3.frac (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401) (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161) := rfl
  have hBridge3 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt4 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge8 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge10 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge9.trans hBridge8
  have hInt11 : (254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2644323047759838034227736982842003201850876818276525725501392926740791655648779203763206401 : Int) * (40325394762485032961601 : Int) * (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 : Int) = (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001 : Int) * 254174212767956367343729542734878175796485228060167849129401119093414485887878486599374304707836161 * 3992848864443462315820609 := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogP4 * (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001) (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001 : Int) * 1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 = (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001 : Int) * 1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 := rfl
  have hBridge19 : (q11EdgeS002G017082P07LogP4 * (q11EdgeS002G017082P07LogY ^ 2)) = q11EdgeS002G017082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 4 q11EdgeS002G017082P07LogP4 q11EdgeS002G017082P07LogP5 q11EdgeS002G017082P07LogP4_exact hBridge19
theorem q11EdgeS002G017082P07LogP6_exact : (q11EdgeS002G017082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P07LogP6 := by
  have hBridge1 : q11EdgeS002G017082P07LogP6 = N3.frac (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601) (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841) := rfl
  have hBridge2 : q11EdgeS002G017082P07LogP5 = N3.frac (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001) (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049) := rfl
  have hBridge3 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hInt4 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge8 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge10 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge9.trans hBridge8
  have hInt11 : (1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106633370780453032338700298453336161065192509687688691746619419308913775344340468020321969629491678206992870408001 : Int) * (40325394762485032961601 : Int) * (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 : Int) = (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601 : Int) * 1014879216821345561965935337278738387812059401468634073106695587549189973201544658692852107619494551074049475409765439242049 * 3992848864443462315820609 := rfl
  have hBridge15 : (q11EdgeS002G017082P07LogP5 * (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601) (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601 : Int) * 4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 = (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601 : Int) * 4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 := rfl
  have hBridge19 : (q11EdgeS002G017082P07LogP5 * (q11EdgeS002G017082P07LogY ^ 2)) = q11EdgeS002G017082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07LogY ^ 2) 5 q11EdgeS002G017082P07LogP5 q11EdgeS002G017082P07LogP6 q11EdgeS002G017082P07LogP5_exact hBridge19
def q11EdgeS002G017082P07LogPositive : QI := ⟨((33773893457 : Rat) / 68719476736), ((270191147657 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082P07LogPositive_exact : logPos q11EdgeS002G017082P07LogArgument q11EdgeS002G017082P07LogK = q11EdgeS002G017082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P07LogArgument q11EdgeS002G017082P07LogK q11EdgeS002G017082P07LogDown q11EdgeS002G017082P07LogUp q11EdgeS002G017082P07LogY q11EdgeS002G017082P07LogH0 q11EdgeS002G017082P07LogP6 q11EdgeS002G017082P07LogPositive
    q11EdgeS002G017082P07LogDown_exact q11EdgeS002G017082P07LogUp_exact q11EdgeS002G017082P07LogY_exact q11EdgeS002G017082P07LogH0_exact q11EdgeS002G017082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P07LogDown = N3.frac (898699788577) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P07LogUp = N3.frac (449349894289) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G017082P07LogY = N3.frac (-200811839199) (1998211416353) := rfl
  have hBridge7 : q11EdgeS002G017082P07LogH0 = N3.frac (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068) (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865) := rfl
  have hBridge8 : q11EdgeS002G017082P07LogP6 = N3.frac (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601) (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898699788577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898699788576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998211416353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998211416352 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200811839199 : Int) * 1 < (0 : Int) * 1998211416353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200811839198 rfl
  have hBridge16 : q11EdgeS002G017082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082P07LogY) = N3.frac (200811839199) (1998211416353) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200811839199) (1998211416353))
  have hInt18 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200811839199 : Int) * (392051902152005691462193253925155968161936131185577337373003774515272269908627376034396021496017547458280450251638692986669068 : Int) * (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) = (-78728663532610648969238758895080995859529881968146325500526207051580909234595007059028440161743623159074564936977388302285517933843196532 : Int) * 1998211416353 * 390728498476218041356885104852314279307642869565424118146077801206438139682594693596748061433505402163509048032759694108188865 := rfl
  have hBridge22 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0) = N3.frac (-78728663532610648969238758895080995859529881968146325500526207051580909234595007059028440161743623159074564936977388302285517933843196532) (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78728663532610648969238758895080995859529881968146325500526207051580909234595007059028440161743623159074564936977388302285517933843196532 : Int) * (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) = (-157457327065221297938477517790161991719059763936292651001052414103161818469190014118056880323487246318149129873954776604571035867686393064 : Int) * 1 * 780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) = N3.frac (-157457327065221297938477517790161991719059763936292651001052414103161818469190014118056880323487246318149129873954776604571035867686393064) (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8097270852096522654610158844021476624786868098034322558393144131286395355146633030356979949670916605884196006401636434575991863311750936260407214051092989363873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200811839199 : Int) * (4300032771576205261893182296173719563929466608581834095854780892333533198607533148604931494428597995473817773475069749733046718236169601 : Int) * (8097270852096522654610158844021476624786868098034322558393144131286395355146633030356979949670916605884196006401636434575991863311750936260407214051092989363873 : Int) = (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * 1998211416353 * 4052259328432380005816926381711804619197812183582027367212623546867144533970839354800920453467267992933061295700387389436151191942139102214413587841 := rfl
  have hBridge32 : ((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) = N3.frac (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599) (8097270852096522654610158844021476624786868098034322558393144131286395355146633030356979949670916605884196006401636434575991863311750936260407214051092989363873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998211416353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200811839199 : Int) * (-200811839199 : Int) * (3992848864443462315820609 : Int) = (40325394762485032961601 : Int) * 1998211416353 * 1998211416353 := rfl
  have hBridge37 : (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) = N3.frac (40325394762485032961601) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082P07LogY ^ 2) = (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogY) := pow_two q11EdgeS002G017082P07LogY
  have hBridge39 : (q11EdgeS002G017082P07LogY ^ 2) = N3.frac (40325394762485032961601) (3992848864443462315820609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3992848864443462315820609 - (40325394762485032961601 : Int) * 1) * (3992848864443462315820609 : Int) = (3952523469680977282859008 : Int) * 1 * 3992848864443462315820609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2)) = N3.frac (3952523469680977282859008) (3992848864443462315820609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8097270852096522654610158844021476624786868098034322558393144131286395355146633030356979949670916605884196006401636434575991863311750936260407214051092989363873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3992848864443462315820609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8015493240497625295089419582389670243074716037682065728752925285345845523633569246522949958983261590898916316855420629048672189865895216363325048092667072741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3952523469680977282859008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * 3992848864443462315820609 * (8015493240497625295089419582389670243074716037682065728752925285345845523633569246522949958983261590898916316855420629048672189865895216363325048092667072741376 : Int) = (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * 8097270852096522654610158844021476624786868098034322558393144131286395355146633030356979949670916605884196006401636434575991863311750936260407214051092989363873 * (3952523469680977282859008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))) = N3.frac (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599) (8015493240497625295089419582389670243074716037682065728752925285345845523633569246522949958983261590898916316855420629048672189865895216363325048092667072741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8015493240497625295089419582389670243074716037682065728752925285345845523633569246522949958983261590898916316855420629048672189865895216363325048092667072741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * (4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 : Int) = (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * 1 * 8015493240497625295089419582389670243074716037682065728752925285345845523633569246522949958983261590898916316855420629048672189865895216363325048092667072741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2)))) = N3.frac (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599) (4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G017082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G017082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G017082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((449349894289 : Int) * 1099511627776 - (898699788577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G017082P07LogUp - q11EdgeS002G017082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898699788577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898699788577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898699788577 : Int) = (1 : Int) * 1099511627776 * (898699788577 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082P07LogUp - q11EdgeS002G017082P07LogDown) / q11EdgeS002G017082P07LogDown) = N3.frac (1) (898699788577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157457327065221297938477517790161991719059763936292651001052414103161818469190014118056880323487246318149129873954776604571035867686393064 : Int) * 4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 - (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * 780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345) * (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) = (-311176890349592914799243457123487240673022961085045897791629589817883277163413973343871607105151685597798331898771379575303819038164882594072020080934318626555871 : Int) * 780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 * 4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) = N3.frac (-311176890349592914799243457123487240673022961085045897791629589817883277163413973343871607105151685597798331898771379575303819038164882594072020080934318626555871) (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-311176890349592914799243457123487240673022961085045897791629589817883277163413973343871607105151685597798331898771379575303819038164882594072020080934318626555871 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880) * (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 : Int) = (72320656174344167055071611754030404933240205663539291678615474128681144477976483512376035564921199215466140633927483518378228049380821429603300957154702546089222225190530339921 : Int) * 1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogK : Rat) * L2.lo)) = N3.frac (72320656174344167055071611754030404933240205663539291678615474128681144477976483512376035564921199215466140633927483518378228049380821429603300957154702546089222225190530339921) (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157457327065221297938477517790161991719059763936292651001052414103161818469190014118056880323487246318149129873954776604571035867686393064 : Int) * 4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 + (863497489476191228825911405573630566041524449180375141889285813006659200554304077347715674437606385054102024541703914018701750758796350821703989599 : Int) * 780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345) * (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) = (-311176890348928021732346789877291288890731265549193923965760700958628527087398845759444792965593944528481374982279721016406707024370482245987746890801606554564641 : Int) * 780758146349644654706592915315231828945211498612227364717820131700448727237435996554000003671951885186822285362071456707215101147273509345 * 4007746620248812647544709791194835121537358018841032864376462642672922761816784623261474979491630795449458158427710314524336094932947608181662524046333536370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) = N3.frac (-311176890348928021732346789877291288890731265549193923965760700958628527087398845759444792965593944528481374982279721016406707024370482245987746890801606554564641) (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898699788577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-311176890348928021732346789877291288890731265549193923965760700958628527087398845759444792965593944528481374982279721016406707024370482245987746890801606554564641 : Int) * 898699788577 + (1 : Int) * 1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880) * (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) = (-311176890347211116411562249423820042018736785812373213789841256009032724599558159601615871605162533987038859393485891350720139894579727068175332528073196759431201 : Int) * 1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 * 898699788577 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogUp - q11EdgeS002G017082P07LogDown) / q11EdgeS002G017082P07LogDown)) = N3.frac (-311176890347211116411562249423820042018736785812373213789841256009032724599558159601615871605162533987038859393485891350720139894579727068175332528073196759431201) (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-311176890347211116411562249423820042018736785812373213789841256009032724599558159601615871605162533987038859393485891350720139894579727068175332528073196759431201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880) * (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 : Int) = (72320656174571313050137700444641575847278948543624540198854371132437128804972404824678130097247765309932840269661065641260281475606466876093451117887954756351006785561723120559 : Int) * 1542982448795792869304713269610011521791882837253797652784938117429075263299462079955667867104277856248041390994668471091869396549184829149940071757838411502714880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogUp - q11EdgeS002G017082P07LogDown) / q11EdgeS002G017082P07LogDown)) + ((q11EdgeS002G017082P07LogK : Rat) * L2.hi)) = N3.frac (72320656174571313050137700444641575847278948543624540198854371132437128804972404824678130097247765309932840269661065641260281475606466876093451117887954756351006785561723120559) (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540382295312 : Int) * 147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 ≤ (72320656174344167055071611754030404933240205663539291678615474128681144477976483512376035564921199215466140633927483518378228049380821429603300957154702546089222225190530339921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37411392323075670796979379342412067538001044911043913499384551095888447059595329944982258860192886289947588656658522746189136048774568046120206864688122693036845787253305245696 rfl
  have hInt115 : (72320656174344167055071611754030404933240205663539291678615474128681144477976483512376035564921199215466140633927483518378228049380821429603300957154702546089222225190530339921 : Int) * 1099511627776 < ((540382295312 : Int)+1) * 147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109738880885141270016534688270237041519604969078766806256259113972649766984924292853524274486391229334293419243071060144499702580870286418405022756992939194963154212746694754303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogK : Rat) * L2.lo))) = N3.frac (540382295312) 1099511627776 := root129_rdn_cert (540382295312 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540382295314 : Int)-1) * 147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 < (72320656174571313050137700444641575847278948543624540198854371132437128804972404824678130097247765309932840269661065641260281475606466876093451117887954756351006785561723120559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140010781892773170894938291713846912891657005054598118734292399303779535217161720239087864449140673777603716554349158982257650165757022760081152678291613865391562805240381046783 rfl
  have hInt119 : (72320656174571313050137700444641575847278948543624540198854371132437128804972404824678130097247765309932840269661065641260281475606466876093451117887954756351006785561723120559 : Int) * 1099511627776 ≤ (540382295314 : Int) * 147150273208216940813514067612649109057606013989810719755643665068538214044519622798506533346584115624241007899729582890688838629644854464525229621681061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7139491315443769918575775898802196165949008935212601021351265764758678827357902559418668897443441846637291345380423908431188463887831704444076943389448022608437194759618953216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogUp - q11EdgeS002G017082P07LogDown) / q11EdgeS002G017082P07LogDown)) + ((q11EdgeS002G017082P07LogK : Rat) * L2.hi))) = N3.frac (540382295314) 1099511627776 := root129_rup_cert (540382295314 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082P07LogPositive.lo = N3.frac (33773893457) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G017082P07LogPositive.hi = N3.frac (270191147657) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540382295312 : Int) * 68719476736 = (33773893457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogK : Rat) * L2.lo))) = q11EdgeS002G017082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540382295314 : Int) * 549755813888 = (270191147657 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082P07LogY * q11EdgeS002G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P07LogY) * q11EdgeS002G017082P07LogP6) / ((1 : Rat) - (q11EdgeS002G017082P07LogY ^ 2))))) + ((q11EdgeS002G017082P07LogUp - q11EdgeS002G017082P07LogDown) / q11EdgeS002G017082P07LogDown)) + ((q11EdgeS002G017082P07LogK : Rat) * L2.hi))) = q11EdgeS002G017082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082P07LogValue : QI := ⟨((33773893457 : Rat) / 68719476736), ((270191147657 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082P07LogValue_exact : logI q11EdgeS002G017082P07LogArgument = q11EdgeS002G017082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P07LogArgument q11EdgeS002G017082P07LogK q11EdgeS002G017082P07LogPositive q11EdgeS002G017082P07LogValue q11EdgeS002G017082P07LogK_exact q11EdgeS002G017082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P07LogArgument = N3.frac (2522474628584136880664014468552584289289) (1543057103244330710606697945148875390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1543057103244330710606697945148875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543057103244330710606697945148875390624 rfl
  have hInt7 : (0 : Int) * 1543057103244330710606697945148875390625 < (2522474628584136880664014468552584289289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2522474628584136880664014468552584289288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P07LogPositive.lo = N3.frac (33773893457) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G017082P07LogPositive.hi = N3.frac (270191147657) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G017082P07LogValue.lo = N3.frac (33773893457) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G017082P07LogValue.hi = N3.frac (270191147657) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33773893457 : Int) * 68719476736 = (33773893457 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G017082P07LogPositive.lo = q11EdgeS002G017082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270191147657 : Int) * 549755813888 = (270191147657 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G017082P07LogPositive.hi = q11EdgeS002G017082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P07AtanMagnitude : Rat := ((49775080094676116483 : Rat) / 6701942267187500000)
def q11EdgeS002G017082P07AtanReduced : Rat := ((6701942267187500000 : Rat) / 49775080094676116483)
def q11EdgeS002G017082P07AtanRatio : Rat := ((-22967311025926116483 : Rat) / 205802262645891965932)
def q11EdgeS002G017082P07AtanDown : Rat := ((-122704314361 : Rat) / 1099511627776)
def q11EdgeS002G017082P07AtanUp : Rat := ((-15338039295 : Rat) / 137438953472)
def q11EdgeS002G017082P07AtanIndex : Nat := 1
theorem q11EdgeS002G017082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P07AtanArgument = q11EdgeS002G017082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P07AtanArgument = N3.frac (49775080094676116483) (6701942267187500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6701942267187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6701942267187499999 rfl
  have hInt5 : (0 : Int) * 6701942267187500000 ≤ (49775080094676116483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49775080094676116483 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P07AtanMagnitude = N3.frac (49775080094676116483) (6701942267187500000) := rfl
  have hInt8 : (6701942267187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6701942267187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49775080094676116483 : Int) * 6701942267187500000 = (49775080094676116483 : Int) * 6701942267187500000 := rfl
  have hBridge11 : q11EdgeS002G017082P07AtanArgument = q11EdgeS002G017082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P07AtanMagnitude = q11EdgeS002G017082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P07AtanMagnitude = N3.frac (49775080094676116483) (6701942267187500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6701942267187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6701942267187499999 rfl
  have hInt5 : (1 : Int) * 6701942267187500000 < (49775080094676116483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43073137827488616482 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6701942267187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6701942267187500000 * (49775080094676116483 : Int) = (6701942267187500000 : Int) * 1 * (49775080094676116483 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P07AtanMagnitude) = N3.frac (6701942267187500000) (49775080094676116483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P07AtanReduced = N3.frac (6701942267187500000) (49775080094676116483) := rfl
  have hInt14 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6701942267187500000 : Int) * 49775080094676116483 = (6701942267187500000 : Int) * 49775080094676116483 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P07AtanMagnitude) = q11EdgeS002G017082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P07AtanIndex_exact : atIdx q11EdgeS002G017082P07AtanReduced = q11EdgeS002G017082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P07AtanReduced = N3.frac (6701942267187500000) (49775080094676116483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (49775080094676116483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49775080094676116482 rfl
  have hInt12 : (1 : Int) * 49775080094676116483 ≤ (6701942267187500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840458042823883517 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G017082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (49775080094676116483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49775080094676116482 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6701942267187500000 : Int) * 8 < (3 : Int) * 49775080094676116483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95709702146528349448 rfl
  have hBridge25 : q11EdgeS002G017082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G017082P07AtanIndex]
theorem q11EdgeS002G017082P07AtanRatio_exact : (q11EdgeS002G017082P07AtanReduced - (q11EdgeS002G017082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P07AtanReduced * ((q11EdgeS002G017082P07AtanIndex : Rat) / 4)) = q11EdgeS002G017082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P07AtanReduced = N3.frac (6701942267187500000) (49775080094676116483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G017082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G017082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G017082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199100320378704465932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6701942267187500000 : Int) * 4 - (1 : Int) * 49775080094676116483) * (199100320378704465932 : Int) = (-22967311025926116483 : Int) * 49775080094676116483 * 4 := rfl
  have hBridge16 : (q11EdgeS002G017082P07AtanReduced - ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-22967311025926116483) (199100320378704465932) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6701942267187500000 : Int) * (1 : Int) * (49775080094676116483 : Int) = (1675485566796875000 : Int) * 49775080094676116483 * 4 := rfl
  have hBridge22 : (q11EdgeS002G017082P07AtanReduced * ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1675485566796875000) (49775080094676116483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 49775080094676116483 + (1675485566796875000 : Int) * 1) * (49775080094676116483 : Int) = (51450565661472991483 : Int) * 1 * 49775080094676116483 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P07AtanReduced * ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51450565661472991483) (49775080094676116483) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199100320378704465932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49775080094676116483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205802262645891965932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51450565661472991483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-22967311025926116483 : Int) * 49775080094676116483 * (205802262645891965932 : Int) = (-22967311025926116483 : Int) * 199100320378704465932 * (51450565661472991483 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P07AtanReduced - ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P07AtanReduced * ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-22967311025926116483) (205802262645891965932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P07AtanRatio = N3.frac (-22967311025926116483) (205802262645891965932) := rfl
  have hInt35 : (205802262645891965932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (205802262645891965932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-22967311025926116483 : Int) * 205802262645891965932 = (-22967311025926116483 : Int) * 205802262645891965932 := rfl
  have hBridge38 : ((q11EdgeS002G017082P07AtanReduced - ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P07AtanReduced * ((q11EdgeS002G017082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P07AtanDown_exact : rdn q11EdgeS002G017082P07AtanRatio = q11EdgeS002G017082P07AtanDown := by
  have hBridge1 : q11EdgeS002G017082P07AtanRatio = N3.frac (-22967311025926116483) (205802262645891965932) := rfl
  have hInt2 : 0 < (205802262645891965932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-122704314361 : Int) * 205802262645891965932 ≤ (-22967311025926116483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152918540830916117644 rfl
  have hInt4 : (-22967311025926116483 : Int) * 1099511627776 < ((-122704314361 : Int)+1) * 205802262645891965932 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52883721814975848287 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P07AtanRatio) = N3.frac (-122704314361) 1099511627776 := root129_rdn_cert (-122704314361 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122704314361 : Int) * 1099511627776 = (-122704314361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P07AtanRatio) = q11EdgeS002G017082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P07AtanUp_exact : rup q11EdgeS002G017082P07AtanRatio = q11EdgeS002G017082P07AtanUp := by
  have hBridge1 : q11EdgeS002G017082P07AtanRatio = N3.frac (-22967311025926116483) (205802262645891965932) := rfl
  have hInt2 : 0 < (205802262645891965932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-122704314360 : Int)-1) * 205802262645891965932 < (-22967311025926116483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152918540830916117643 rfl
  have hInt4 : (-22967311025926116483 : Int) * 1099511627776 ≤ (-122704314360 : Int) * 205802262645891965932 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52883721814975848288 rfl
  have hBridge5 : (rup q11EdgeS002G017082P07AtanRatio) = N3.frac (-122704314360) 1099511627776 := root129_rup_cert (-122704314360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P07AtanUp = N3.frac (-15338039295) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122704314360 : Int) * 137438953472 = (-15338039295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P07AtanRatio) = q11EdgeS002G017082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P07AtanH0 : Rat := ((8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G017082P07AtanH1 : Rat := ((2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G017082P07AtanH2 : Rat := ((1213637037427512129394805789384542650554424160180785123167411608644702700693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G017082P07AtanH3 : Rat := ((143301389119785009834997428609916665533511008866015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G017082P07AtanH4 : Rat := ((13162676876895692924223047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P07AtanP1 : Rat := ((15056348762803110838321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082P07AtanP2 : Rat := ((226693638067162766397251328035832659402099041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082P07AtanP3 : Rat := ((3413178477047862308407906680498418955996949693581427865444580150161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082P07AtanP4 : Rat := ((51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082P07AtanP5 : Rat := ((773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082P07AtanP6 : Rat := ((11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082P07AtanH6_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 6 0 = q11EdgeS002G017082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P07AtanH5_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 5 1 = q11EdgeS002G017082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15056348762803110838321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH6)) = q11EdgeS002G017082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P07AtanDown ^ 2) 5 0 q11EdgeS002G017082P07AtanH6 q11EdgeS002G017082P07AtanH5 q11EdgeS002G017082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1aab72455787c794 : q11EdgeS002G017082P07AtanH4 = N3.frac (13162676876895692924223047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanH4_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 4 2 = q11EdgeS002G017082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH4 = N3.frac (13162676876895692924223047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1aab72455787c794
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15056348762803110838321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15056348762803110838321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH5) = N3.frac (-15056348762803110838321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15056348762803110838321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13162676876895692924223047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH5)) = N3.frac (13162676876895692924223047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13162676876895692924223047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13162676876895692924223047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH5)) = q11EdgeS002G017082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P07AtanDown ^ 2) 4 1 q11EdgeS002G017082P07AtanH5 q11EdgeS002G017082P07AtanH4 q11EdgeS002G017082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_499b3ae48a78feb9 : q11EdgeS002G017082P07AtanH3 = N3.frac (143301389119785009834997428609916665533511008866015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanH3_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 3 3 = q11EdgeS002G017082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH3 = N3.frac (143301389119785009834997428609916665533511008866015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_499b3ae48a78feb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P07AtanH4 = N3.frac (13162676876895692924223047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1aab72455787c794
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15056348762803110838321 : Int) * (13162676876895692924223047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-198181853710625581023909975570764773203758984087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH4) = N3.frac (-198181853710625581023909975570764773203758984087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-198181853710625581023909975570764773203758984087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143301389119785009834997428609916665533511008866015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH4)) = N3.frac (143301389119785009834997428609916665533511008866015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143301389119785009834997428609916665533511008866015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143301389119785009834997428609916665533511008866015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH4)) = q11EdgeS002G017082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P07AtanDown ^ 2) 3 2 q11EdgeS002G017082P07AtanH4 q11EdgeS002G017082P07AtanH3 q11EdgeS002G017082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f407fa84fc2d91d : q11EdgeS002G017082P07AtanH2 = N3.frac (1213637037427512129394805789384542650554424160180785123167411608644702700693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanH2_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 2 4 = q11EdgeS002G017082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH2 = N3.frac (1213637037427512129394805789384542650554424160180785123167411608644702700693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f407fa84fc2d91d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P07AtanH3 = N3.frac (143301389119785009834997428609916665533511008866015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_499b3ae48a78feb9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15056348762803110838321 : Int) * (143301389119785009834997428609916665533511008866015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2157595692781642201283875726059976182804436070803762962172297770216560815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH3) = N3.frac (-2157595692781642201283875726059976182804436070803762962172297770216560815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2157595692781642201283875726059976182804436070803762962172297770216560815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213637037427512129394805789384542650554424160180785123167411608644702700693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH3)) = N3.frac (1213637037427512129394805789384542650554424160180785123167411608644702700693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213637037427512129394805789384542650554424160180785123167411608644702700693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213637037427512129394805789384542650554424160180785123167411608644702700693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH3)) = q11EdgeS002G017082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P07AtanDown ^ 2) 2 3 q11EdgeS002G017082P07AtanH3 q11EdgeS002G017082P07AtanH2 q11EdgeS002G017082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ecc2e225cf0b746 : q11EdgeS002G017082P07AtanH1 = N3.frac (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanH1_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 1 5 = q11EdgeS002G017082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH1 = N3.frac (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ecc2e225cf0b746
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P07AtanH2 = N3.frac (1213637037427512129394805789384542650554424160180785123167411608644702700693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f407fa84fc2d91d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15056348762803110838321 : Int) * (1213637037427512129394805789384542650554424160180785123167411608644702700693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18272942506963754972699292075738049782506907028486796728107882019745043181283421448655367977656453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH2) = N3.frac (-18272942506963754972699292075738049782506907028486796728107882019745043181283421448655367977656453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18272942506963754972699292075738049782506907028486796728107882019745043181283421448655367977656453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH2)) = N3.frac (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH2)) = q11EdgeS002G017082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P07AtanDown ^ 2) 1 4 q11EdgeS002G017082P07AtanH2 q11EdgeS002G017082P07AtanH1 q11EdgeS002G017082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce6ab3509c16c40c : q11EdgeS002G017082P07AtanH0 = N3.frac (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanH0_exact : hsum (-q11EdgeS002G017082P07AtanDown ^ 2) 0 6 = q11EdgeS002G017082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge8 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (-15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P07AtanH0 = N3.frac (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce6ab3509c16c40c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P07AtanH1 = N3.frac (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ecc2e225cf0b746
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15056348762803110838321 : Int) * (2448792083981687390193550778550094642583616816293447152560725175014918740095356413827865842434088827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36869867664019730431452040800557350827055720266781443830843763013290059481131240136325622362823161910307044147039749539467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH1) = N3.frac (-36869867664019730431452040800557350827055720266781443830843763013290059481131240136325622362823161910307044147039749539467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36869867664019730431452040800557350827055720266781443830843763013290059481131240136325622362823161910307044147039749539467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH1)) = N3.frac (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P07AtanDown ^ 2)) * q11EdgeS002G017082P07AtanH1)) = q11EdgeS002G017082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P07AtanDown ^ 2) 0 5 q11EdgeS002G017082P07AtanH1 q11EdgeS002G017082P07AtanH0 q11EdgeS002G017082P07AtanH1_exact hBridge33
theorem q11EdgeS002G017082P07AtanP0_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9ae671c3303430d : q11EdgeS002G017082P07AtanP1 = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanP1_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP1 = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9ae671c3303430d
  have hBridge2 : q11EdgeS002G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge10 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15056348762803110838321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07AtanP0 * (q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15056348762803110838321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15056348762803110838321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P07AtanP0 * (q11EdgeS002G017082P07AtanDown ^ 2)) = q11EdgeS002G017082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07AtanDown ^ 2) 0 q11EdgeS002G017082P07AtanP0 q11EdgeS002G017082P07AtanP1 q11EdgeS002G017082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4508eb2af87287ff : q11EdgeS002G017082P07AtanP2 = N3.frac (226693638067162766397251328035832659402099041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanP2_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP2 = N3.frac (226693638067162766397251328035832659402099041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4508eb2af87287ff
  have hBridge2 : q11EdgeS002G017082P07AtanP1 = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9ae671c3303430d
  have hBridge3 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge10 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15056348762803110838321 : Int) * (15056348762803110838321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (226693638067162766397251328035832659402099041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07AtanP1 * (q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (226693638067162766397251328035832659402099041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226693638067162766397251328035832659402099041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (226693638067162766397251328035832659402099041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P07AtanP1 * (q11EdgeS002G017082P07AtanDown ^ 2)) = q11EdgeS002G017082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07AtanDown ^ 2) 1 q11EdgeS002G017082P07AtanP1 q11EdgeS002G017082P07AtanP2 q11EdgeS002G017082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4eafb50cabeb0d98 : q11EdgeS002G017082P07AtanP3 = N3.frac (3413178477047862308407906680498418955996949693581427865444580150161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanP3_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP3 = N3.frac (3413178477047862308407906680498418955996949693581427865444580150161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4eafb50cabeb0d98
  have hBridge2 : q11EdgeS002G017082P07AtanP2 = N3.frac (226693638067162766397251328035832659402099041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4508eb2af87287ff
  have hBridge3 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge10 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226693638067162766397251328035832659402099041 : Int) * (15056348762803110838321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3413178477047862308407906680498418955996949693581427865444580150161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07AtanP2 * (q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (3413178477047862308407906680498418955996949693581427865444580150161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3413178477047862308407906680498418955996949693581427865444580150161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3413178477047862308407906680498418955996949693581427865444580150161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P07AtanP2 * (q11EdgeS002G017082P07AtanDown ^ 2)) = q11EdgeS002G017082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07AtanDown ^ 2) 2 q11EdgeS002G017082P07AtanP2 q11EdgeS002G017082P07AtanP3 q11EdgeS002G017082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36fbc159ff1ae22f : q11EdgeS002G017082P07AtanP4 = N3.frac (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanP4_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP4 = N3.frac (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36fbc159ff1ae22f
  have hBridge2 : q11EdgeS002G017082P07AtanP3 = N3.frac (3413178477047862308407906680498418955996949693581427865444580150161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4eafb50cabeb0d98
  have hBridge3 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge10 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3413178477047862308407906680498418955996949693581427865444580150161 : Int) * (15056348762803110838321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07AtanP3 * (q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P07AtanP3 * (q11EdgeS002G017082P07AtanDown ^ 2)) = q11EdgeS002G017082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07AtanDown ^ 2) 3 q11EdgeS002G017082P07AtanP3 q11EdgeS002G017082P07AtanP4 q11EdgeS002G017082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed2bc7c173dae1e6 : q11EdgeS002G017082P07AtanP5 = N3.frac (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanP5_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP5 = N3.frac (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed2bc7c173dae1e6
  have hBridge2 : q11EdgeS002G017082P07AtanP4 = N3.frac (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36fbc159ff1ae22f
  have hBridge3 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge10 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51390005540125787709984950695680351972081827544596798666809851529379732802443676773119681 : Int) * (15056348762803110838321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07AtanP4 * (q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P07AtanP4 * (q11EdgeS002G017082P07AtanDown ^ 2)) = q11EdgeS002G017082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07AtanDown ^ 2) 4 q11EdgeS002G017082P07AtanP4 q11EdgeS002G017082P07AtanP5 q11EdgeS002G017082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11eff2345a980eaf : q11EdgeS002G017082P07AtanP6 = N3.frac (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanP6_exact : (q11EdgeS002G017082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P07AtanP6 = N3.frac (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11eff2345a980eaf
  have hBridge2 : q11EdgeS002G017082P07AtanP5 = N3.frac (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed2bc7c173dae1e6
  have hBridge3 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122704314361 : Int) * (-122704314361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15056348762803110838321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P07AtanDown ^ 2) = (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanDown) := pow_two q11EdgeS002G017082P07AtanDown
  have hBridge10 : (q11EdgeS002G017082P07AtanDown ^ 2) = N3.frac (15056348762803110838321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (773745846334517915542157983217094398738080182339534491503136642555014861628425344529806187832830625126374095601 : Int) * (15056348762803110838321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P07AtanP5 * (q11EdgeS002G017082P07AtanDown ^ 2)) = N3.frac (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P07AtanP5 * (q11EdgeS002G017082P07AtanDown ^ 2)) = q11EdgeS002G017082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P07AtanDown ^ 2) 5 q11EdgeS002G017082P07AtanP5 q11EdgeS002G017082P07AtanP6 q11EdgeS002G017082P07AtanP5_exact hBridge19
def q11EdgeS002G017082P07AtanSeries : QI := ⟨((-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729 : Rat) / (45045 * 2 ^ 520)), ((-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G017082P07AtanShifted : QI := ⟨((1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G017082P07AtanPositive : QI := ⟨((21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G017082P07AtanValue : QI := ⟨((3085841065 : Rat) / 2147483648), ((789975312641 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a783d0c70558c57a : q11EdgeS002G017082P07AtanSeries.lo = N3.frac (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a8eb7dbd16dc4c9 : q11EdgeS002G017082P07AtanSeries.hi = N3.frac (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanSeries_exact : atser q11EdgeS002G017082P07AtanRatio = q11EdgeS002G017082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P07AtanRatio q11EdgeS002G017082P07AtanDown q11EdgeS002G017082P07AtanUp q11EdgeS002G017082P07AtanH0 q11EdgeS002G017082P07AtanP6 q11EdgeS002G017082P07AtanSeries
    q11EdgeS002G017082P07AtanDown_exact q11EdgeS002G017082P07AtanUp_exact q11EdgeS002G017082P07AtanH0_exact q11EdgeS002G017082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P07AtanDown = N3.frac (-122704314361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P07AtanUp = N3.frac (-15338039295) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G017082P07AtanH0 = N3.frac (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce6ab3509c16c40c
  have hBridge7 : q11EdgeS002G017082P07AtanP6 = N3.frac (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11eff2345a980eaf
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-122704314361 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122704314360 rfl
  have hBridge11 : q11EdgeS002G017082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-122704314361 : Int) * (8910625959907118532726307890189878793725374851886478028127390907400053950807223499255395526752854424015097446738530315008373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1093372248937730454801337949732733555485765870128442213848462774056349261168209581962220502140075434798418104914653077943915756939144653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanH0) = N3.frac (-1093372248937730454801337949732733555485765870128442213848462774056349261168209581962220502140075434798418104914653077943915756939144653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G017082P07AtanDown) = N3.frac (122704314361) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-122704314361) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (122704314361 : Int) * (11649787316182764730837097237569572000796131246732917424544370991782013049174114549005789361925274744659246501402630782447177308325921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) = N3.frac (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) / (13 : Rat)) = N3.frac (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1093372248937730454801337949732733555485765870128442213848462774056349261168209581962220502140075434798418104914653077943915756939144653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanH0) - (((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) / (13 : Rat))) = N3.frac (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1093372248937730454801337949732733555485765870128442213848462774056349261168209581962220502140075434798418104914653077943915756939144653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1429479165083680466062738730119461462393912230771730753867946995368629476771264703045030117874628516459962188533497834961813845317929633028851481 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17183477248477216844774362114234165748322836143557285253853388807966992321193252461279677728287218221646174295631802222090682383665118247045199563679687503818399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanH0) + (((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) / (13 : Rat))) = N3.frac (-17183477248477216844774362114234165748322836143557285253853388807966992321193252461279677728287218221646174295631802222090682383665118247045199563679687503818399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15338039295 : Int) * 1099511627776 - (-122704314361 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G017082P07AtanUp - q11EdgeS002G017082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17183477248477216844774362114234165748322836143557285253853388807966992321193252461279677728287218221646174295631802222090682383665118247045199563679687503818399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanH0) + (((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P07AtanUp - q11EdgeS002G017082P07AtanDown)) = N3.frac (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G017082P07AtanSeries.lo = N3.frac (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a783d0c70558c57a
  have hBridge53 : q11EdgeS002G017082P07AtanSeries.hi = N3.frac (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a8eb7dbd16dc4c9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanH0) - (((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) / (13 : Rat))) = q11EdgeS002G017082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G017082P07AtanDown * q11EdgeS002G017082P07AtanH0) + (((-q11EdgeS002G017082P07AtanDown) * q11EdgeS002G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P07AtanUp - q11EdgeS002G017082P07AtanDown)) = q11EdgeS002G017082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8ccfbc58de71fc85 : q11EdgeS002G017082P07AtanShifted.lo = N3.frac (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1bcd6237d2817a2 : q11EdgeS002G017082P07AtanShifted.hi = N3.frac (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanShifted_exact : atanS q11EdgeS002G017082P07AtanReduced = q11EdgeS002G017082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P07AtanReduced q11EdgeS002G017082P07AtanRatio q11EdgeS002G017082P07AtanIndex q11EdgeS002G017082P07AtanSeries q11EdgeS002G017082P07AtanShifted
    q11EdgeS002G017082P07AtanIndex_exact q11EdgeS002G017082P07AtanRatio_exact q11EdgeS002G017082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G017082P07AtanSeries.lo = N3.frac (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a783d0c70558c57a
  have hBridge9 : q11EdgeS002G017082P07AtanSeries.hi = N3.frac (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a8eb7dbd16dc4c9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17183477248487123135388392019863980527722564011491675065612636902091297193871157063553702592679320280363045471250869760057219523661403616993252816036577444581729 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G017082P07AtanSeries.lo) = N3.frac (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17183477248336597681325378244171581701106802967314839650517045182476541595946927591304541385928899033233679299790907817978318622336792792980726022868065662840479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G017082P07AtanSeries.hi) = N3.frac (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G017082P07AtanShifted.lo = N3.frac (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ccfbc58de71fc85
  have hBridge21 : q11EdgeS002G017082P07AtanShifted.hi = N3.frac (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1bcd6237d2817a2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G017082P07AtanSeries.lo) = q11EdgeS002G017082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G017082P07AtanSeries.hi) = q11EdgeS002G017082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G017082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fd1e66a0b1e4549f : q11EdgeS002G017082P07AtanPositive.lo = N3.frac (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b521ad7b5b8b959 : q11EdgeS002G017082P07AtanPositive.hi = N3.frac (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P07AtanPositive_exact : atanP q11EdgeS002G017082P07AtanMagnitude = q11EdgeS002G017082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P07AtanMagnitude q11EdgeS002G017082P07AtanReduced q11EdgeS002G017082P07AtanShifted q11EdgeS002G017082P07AtanPositive
    q11EdgeS002G017082P07AtanReduced_exact q11EdgeS002G017082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P07AtanMagnitude = N3.frac (49775080094676116483) (6701942267187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6701942267187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6701942267187499999 rfl
  have hInt7 : (1 : Int) * 6701942267187500000 < (49775080094676116483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43073137827488616482 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P07AtanShifted.lo = N3.frac (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ccfbc58de71fc85
  have hBridge24 : q11EdgeS002G017082P07AtanShifted.hi = N3.frac (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1bcd6237d2817a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1973463354583524518843024437649203540895713873522307468595328511550617231740100605366965578655925071841422039813133832873334609975087205372780554788291889270757497673846598033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P07AtanShifted.hi) = N3.frac (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1973463354569169292863005956748154676414062494349843405659738393837670264606540131088689707431848928195446271678677468956188574430573495421111915307895712173266481562055628399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P07AtanShifted.lo) = N3.frac (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P07AtanPositive.lo = N3.frac (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd1e66a0b1e4549f
  have hBridge46 : q11EdgeS002G017082P07AtanPositive.hi = N3.frac (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b521ad7b5b8b959
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P07AtanShifted.hi) = q11EdgeS002G017082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P07AtanShifted.lo) = q11EdgeS002G017082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P07AtanValue_exact : atanI q11EdgeS002G017082P07AtanArgument = q11EdgeS002G017082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P07AtanArgument q11EdgeS002G017082P07AtanMagnitude q11EdgeS002G017082P07AtanPositive q11EdgeS002G017082P07AtanValue
    q11EdgeS002G017082P07AtanMagnitude_exact q11EdgeS002G017082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P07AtanArgument = N3.frac (49775080094676116483) (6701942267187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6701942267187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6701942267187499999 rfl
  have hInt7 : (0 : Int) * 6701942267187500000 ≤ (49775080094676116483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49775080094676116483 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P07AtanPositive.lo = N3.frac (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd1e66a0b1e4549f
  have hBridge10 : q11EdgeS002G017082P07AtanPositive.hi = N3.frac (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b521ad7b5b8b959
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1579950625280 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9606565065233317020482452300586743124103236855736093323370332688622573568230830790443654942127675670753837512405649079851471369800638678032313435517122576072957197164899991552 rfl
  have hInt13 : (21187909623876972411129944190216194916033718940409619089292453815121999922444601047241640369043962279645254786184719261536894605484644890034323217190323054872727422058299414127 : Int) * 1099511627776 < ((1579950625280 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5138422928034854032991960688773177257056627240664892020857153278966461117674025742028035188754359605132331556246945260009547762310302074976404917009221615927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P07AtanPositive.lo) = N3.frac (1579950625280) 1099511627776 := root129_rdn_cert (1579950625280 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1579950625282 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10645315037409019503162355908644043972900739567622510026408550759226402661887745750879351600609731770455641431263798845638655461327580545273190896617251981213317128443444330495 rfl
  have hInt17 : (21187909623891327637183687611083584635782742384528882754133843253316951816299298951357861413697562705953589004973585801833471486372421571685296952331273935735262029932722104721 : Int) * 1099511627776 ≤ (1579950625282 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4099672955859151550312057080715876408259124528778475317818935208362632024017110781592338530272303505430527637388795494222363670783360207735527455909092210786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G017082P07AtanPositive.hi) = N3.frac (1579950625282) 1099511627776 := root129_rup_cert (1579950625282 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P07AtanValue.lo = N3.frac (3085841065) (2147483648) := rfl
  have hBridge20 : q11EdgeS002G017082P07AtanValue.hi = N3.frac (789975312641) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579950625280 : Int) * 2147483648 = (3085841065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P07AtanPositive.lo) = q11EdgeS002G017082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579950625282 : Int) * 549755813888 = (789975312641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P07AtanPositive.hi) = q11EdgeS002G017082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P07 : EV := ⟨⟨((-781297760717 : Rat) / 1099511627776), ((-781297760715 : Rat) / 1099511627776)⟩, ⟨((33773893457 : Rat) / 137438953472), ((270191147657 : Rat) / 1099511627776)⟩, ⟨((3085841065 : Rat) / 2147483648), ((789975312641 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G017082P07AtU_exact : edge q11EdgeS002G017082P07U q11EdgeS002G017082Y = q11EdgeS002G017082P07 := by
  refine q11Edge082_exact q11EdgeS002G017082P07U q11EdgeS002G017082Y q11EdgeS002G017082P07LogArgument q11EdgeS002G017082P07AtanArgument q11EdgeS002G017082P07LogValue q11EdgeS002G017082P07AtanValue q11EdgeS002G017082P07
    q11EdgeS002G017082P07LogArgument_exact q11EdgeS002G017082P07AtanArgument_exact q11EdgeS002G017082P07LogValue_exact q11EdgeS002G017082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P07U = N3.frac (49775080094676116483) (39281765531151100625) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (39281765531151100625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39281765531151100624 rfl
  have hInt18 : (0 : Int) * 39281765531151100625 ≤ (49775080094676116483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49775080094676116483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P07LogValue.lo = N3.frac (33773893457) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G017082P07LogValue.hi = N3.frac (270191147657) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (33773893457 : Int) * (137438953472 : Int) = (33773893457 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) = N3.frac (33773893457) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270191147657 : Int) * (1099511627776 : Int) = (270191147657 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) = N3.frac (270191147657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P07AtanValue.lo = N3.frac (3085841065) (2147483648) := rfl
  have hBridge37 : q11EdgeS002G017082P07AtanValue.hi = N3.frac (789975312641) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((33773893457 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103665060015 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) - (1 : Rat)) = N3.frac (-103665060015) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1079768949026777897080193024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49775080094676116483 : Int) * (-103665060015 : Int) * (1079768949026777897080193024000 : Int) = (-1031987333053206299439465145449 : Int) * 39281765531151100625 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1031987333053206299439465145449) (1079768949026777897080193024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4217847457135851160469504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (3085841065 : Int) * (4217847457135851160469504 : Int) = (1034056433167319477734375 : Int) * 62850824849841761 * 2147483648 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.lo) = N3.frac (1034056433167319477734375) (4217847457135851160469504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1079768949026777897080193024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4217847457135851160469504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1079768949026777897080193024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1031987333053206299439465145449 : Int) * 4217847457135851160469504 + (1034056433167319477734375 : Int) * 1079768949026777897080193024000) * (1079768949026777897080193024000 : Int) = (-767268886162372513139465145449 : Int) * 1079768949026777897080193024000 * 4217847457135851160469504 := rfl
  have hBridge57 : ((q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.lo)) = N3.frac (-767268886162372513139465145449) (1079768949026777897080193024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270191147657 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829320480119 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) - (1 : Rat)) = N3.frac (-829320480119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39281765531151100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49775080094676116483 : Int) * (-829320480119 : Int) * (43190757961071115883207720960000 : Int) = (-41279493322078476897483929701477 : Int) * 39281765531151100625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41279493322078476897483929701477) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (789975312641 : Int) * (1079768949026777897080193024 : Int) = (264718446891168883413359375 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.hi) = N3.frac (264718446891168883413359375) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41279493322078476897483929701477 : Int) * 1079768949026777897080193024 + (264718446891168883413359375 : Int) * 43190757961071115883207720960000) * (43190757961071115883207720960000 : Int) = (-30690755446431721560949554701477 : Int) * 43190757961071115883207720960000 * 1079768949026777897080193024 := rfl
  have hBridge77 : ((q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.hi)) = N3.frac (-30690755446431721560949554701477) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1079768949026777897080193024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-781297760717 : Int) * 1079768949026777897080193024000 ≤ (-767268886162372513139465145449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101443694411832046678049816576 rfl
  have hInt80 : (-767268886162372513139465145449 : Int) * 1099511627776 < ((-781297760717 : Int)+1) * 1079768949026777897080193024000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 978325254614945850402143207423 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.lo))) = N3.frac (-781297760717) 1099511627776 := root129_rdn_cert (-781297760717 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43190757961071115883207720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-781297760715 : Int)-1) * 43190757961071115883207720960000 < (-30690755446431721560949554701477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30332996055892487086447785934847 rfl
  have hInt84 : (-30690755446431721560949554701477 : Int) * 1099511627776 ≤ (-781297760715 : Int) * 43190757961071115883207720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12857761905178628796759935025152 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.hi))) = N3.frac (-781297760715) 1099511627776 := root129_rup_cert (-781297760715 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P07.g.lo = N3.frac (-781297760717) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-781297760717 : Int) * 1099511627776 = (-781297760717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.lo))) = q11EdgeS002G017082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P07.g.hi = N3.frac (-781297760715) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-781297760715 : Int) * 1099511627776 = (-781297760715 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P07AtanValue.hi))) = q11EdgeS002G017082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P07.l.lo = N3.frac (33773893457) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33773893457 : Int) * 137438953472 = (33773893457 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.lo) = q11EdgeS002G017082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P07.l.hi = N3.frac (270191147657) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270191147657 : Int) * 1099511627776 = (270191147657 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P07LogValue.hi) = q11EdgeS002G017082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P07.a.lo = N3.frac (3085841065) (2147483648) := rfl
  have hInt107 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3085841065 : Int) * 2147483648 = (3085841065 : Int) * 2147483648 := rfl
  have hBridge110 : q11EdgeS002G017082P07AtanValue.lo = q11EdgeS002G017082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P07.a.hi = N3.frac (789975312641) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (789975312641 : Int) * 549755813888 = (789975312641 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G017082P07AtanValue.hi = q11EdgeS002G017082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P07_exact : edge (q11EdgeS002G017082X - pinnedEdge 7) q11EdgeS002G017082Y = q11EdgeS002G017082P07 := by
  rw [q11EdgeS002G017082P07U_exact]
  exact q11EdgeS002G017082P07AtU_exact

end Li2Lean.P0.Q11Data
end
