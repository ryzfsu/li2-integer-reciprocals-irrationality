/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G033.Coordinates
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
def q11EdgeS000G033082F00U : Rat := ((3633288795521720148861 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082F00LogArgument : Rat := ((13206199394889274571017623538717543999597321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082F00AtanArgument : Rat := ((3633288795521720148861 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082F00U_exact : q11EdgeS000G033082X + frequencyEdge 0 = q11EdgeS000G033082F00U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 2 + (1 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (3633288795521720148861 : Int) * 1250825601834534445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G033082X + frequencyEdge 0) = N3.frac (3633288795521720148861) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082F00U = N3.frac (3633288795521720148861) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633288795521720148861 : Int) * 1250825601834534445000 = (3633288795521720148861 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X + frequencyEdge 0) = q11EdgeS000G033082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082F00LogArgument_exact : q11EdgeS000G033082F00U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082F00LogArgument := by
  have hBridge1 : q11EdgeS000G033082F00U = N3.frac (3633288795521720148861) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633288795521720148861 : Int) * (3633288795521720148861 : Int) * (1564564686204725299141100629891458025000000 : Int) = (13200787471663671967236998538717543999597321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082F00U * q11EdgeS000G033082F00U) = N3.frac (13200787471663671967236998538717543999597321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00U ^ 2) = (q11EdgeS000G033082F00U * q11EdgeS000G033082F00U) := pow_two q11EdgeS000G033082F00U
  have hBridge8 : (q11EdgeS000G033082F00U ^ 2) = N3.frac (13200787471663671967236998538717543999597321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt10 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14713154965000000 : Int) * (14713154965000000 : Int) * (62582587448189011965644025195658321 : Int) = (216476929024104151225000000000000 : Int) * 250165120366906889 * 250165120366906889 := rfl
  have hBridge14 : (q11EdgeS000G033082Y * q11EdgeS000G033082Y) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G033082Y ^ 2) = (q11EdgeS000G033082Y * q11EdgeS000G033082Y) := pow_two q11EdgeS000G033082Y
  have hBridge16 : (q11EdgeS000G033082Y ^ 2) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := hBridge15.trans hBridge14
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13200787471663671967236998538717543999597321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (13206199394889274571017623538717543999597321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082F00U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (13206199394889274571017623538717543999597321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082F00LogArgument = N3.frac (13206199394889274571017623538717543999597321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13206199394889274571017623538717543999597321 : Int) * 1564564686204725299141100629891458025000000 = (13206199394889274571017623538717543999597321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082F00U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082F00AtanArgument_exact : q11EdgeS000G033082F00U / q11EdgeS000G033082Y = q11EdgeS000G033082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G033082F00U = N3.frac (3633288795521720148861) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633288795521720148861 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (3633288795521720148861 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082F00U / q11EdgeS000G033082Y) = N3.frac (3633288795521720148861) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082F00AtanArgument = N3.frac (3633288795521720148861) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633288795521720148861 : Int) * 73565774825000000000 = (3633288795521720148861 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082F00U / q11EdgeS000G033082Y) = q11EdgeS000G033082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082F00LogK : Int := 3
def q11EdgeS000G033082F00LogDown : Rat := ((1160096632743 : Rat) / 1099511627776)
def q11EdgeS000G033082F00LogUp : Rat := ((145012079093 : Rat) / 137438953472)
def q11EdgeS000G033082F00LogY : Rat := ((60585004967 : Rat) / 2259608260519)
theorem q11EdgeS000G033082F00LogK_exact : logRed q11EdgeS000G033082F00LogArgument = q11EdgeS000G033082F00LogK := by
  have hBridge1 : q11EdgeS000G033082F00LogArgument = N3.frac (13206199394889274571017623538717543999597321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (413212512229910418943901609366665350977081 : Int) * 13206199394889274571017623538717543999597321 + (-3487849928537418633073070765492622258417196 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082F00LogArgument.num = (13206199394889274571017623538717543999597321 : Int) ∧ q11EdgeS000G033082F00LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (413212512229910418943901609366665350977081) (-3487849928537418633073070765492622258417196) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13206199394889274571017623538717543999597321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13206199394889274571017623538717543999597321 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13206199394889274571017623538717543999597321 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12516517489637802393128805039131664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13206199394889274571017623538717543999597321 : Int) * 1 * (12516517489637802393128805039131664200000000 : Int) = (13206199394889274571017623538717543999597321 : Int) * 1564564686204725299141100629891458025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082F00LogArgument / pow2z (3 : Int)) = N3.frac (13206199394889274571017623538717543999597321) (12516517489637802393128805039131664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12516517489637802393128805039131664200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12516517489637802393128805039131664199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13206199394889274571017623538717543999597321 : Int) * 3 ≤ (4 : Int) * 12516517489637802393128805039131664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10447471773883385859462349540374024801208037 rfl
  have hBridge42 : (q11EdgeS000G033082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12516517489637802393128805039131664200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12516517489637802393128805039131664199999999 rfl
  have hInt45 : (2 : Int) * 12516517489637802393128805039131664200000000 ≤ (13206199394889274571017623538717543999597321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14585563205392218926795260537889303598791963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G033082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13206199394889274571017623538717543999597321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G033082F00LogDown_exact : rdn (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK) = q11EdgeS000G033082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogArgument = N3.frac (13206199394889274571017623538717543999597321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12516517489637802393128805039131664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13206199394889274571017623538717543999597321 : Int) * 1 * (12516517489637802393128805039131664200000000 : Int) = (13206199394889274571017623538717543999597321 : Int) * 1564564686204725299141100629891458025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK) = N3.frac (13206199394889274571017623538717543999597321) (12516517489637802393128805039131664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12516517489637802393128805039131664200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160096632743 : Int) * 12516517489637802393128805039131664200000000 ≤ (13206199394889274571017623538717543999597321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11450547912237523662526175436351000638788096 rfl
  have hInt18 : (13206199394889274571017623538717543999597321 : Int) * 1099511627776 < ((1160096632743 : Int)+1) * 12516517489637802393128805039131664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1065969577400278730602629602780663561211903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK)) = N3.frac (1160096632743) 1099511627776 := root129_rdn_cert (1160096632743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F00LogDown = N3.frac (1160096632743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160096632743 : Int) * 1099511627776 = (1160096632743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK)) = q11EdgeS000G033082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F00LogUp_exact : rup (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK) = q11EdgeS000G033082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogArgument = N3.frac (13206199394889274571017623538717543999597321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12516517489637802393128805039131664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13206199394889274571017623538717543999597321 : Int) * 1 * (12516517489637802393128805039131664200000000 : Int) = (13206199394889274571017623538717543999597321 : Int) * 1564564686204725299141100629891458025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK) = N3.frac (13206199394889274571017623538717543999597321) (12516517489637802393128805039131664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12516517489637802393128805039131664200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160096632744 : Int)-1) * 12516517489637802393128805039131664200000000 < (13206199394889274571017623538717543999597321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11450547912237523662526175436351000638788095 rfl
  have hInt18 : (13206199394889274571017623538717543999597321 : Int) * 1099511627776 ≤ (1160096632744 : Int) * 12516517489637802393128805039131664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065969577400278730602629602780663561211904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK)) = N3.frac (1160096632744) 1099511627776 := root129_rup_cert (1160096632744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F00LogUp = N3.frac (145012079093) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160096632744 : Int) * 137438953472 = (145012079093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082F00LogArgument / pow2z q11EdgeS000G033082F00LogK)) = q11EdgeS000G033082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F00LogY_exact : logCoordinate q11EdgeS000G033082F00LogDown = q11EdgeS000G033082F00LogY := by
  have hBridge1 : q11EdgeS000G033082F00LogDown = N3.frac (1160096632743) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160096632743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60585004967 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082F00LogDown - (1 : Rat)) = N3.frac (60585004967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160096632743 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259608260519 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082F00LogDown + (1 : Rat)) = N3.frac (2259608260519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60585004967 : Int) * 1099511627776 * (2259608260519 : Int) = (60585004967 : Int) * 1099511627776 * (2259608260519 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082F00LogDown - (1 : Rat)) / (q11EdgeS000G033082F00LogDown + (1 : Rat))) = N3.frac (60585004967) (2259608260519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082F00LogDown = ((q11EdgeS000G033082F00LogDown - (1 : Rat)) / (q11EdgeS000G033082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082F00LogDown = N3.frac (60585004967) (2259608260519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt23 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60585004967 : Int) * 2259608260519 = (60585004967 : Int) * 2259608260519 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082F00LogDown = q11EdgeS000G033082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082F00LogH0 : Rat := ((12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028 : Rat) / 12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465)
def q11EdgeS000G033082F00LogH1 : Rat := ((785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467 : Rat) / 2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065)
def q11EdgeS000G033082F00LogH2 : Rat := ((92290124609601313596384846034180989327896988362785800526679772049830015968608 : Rat) / 461213659786047527093667193045245226100346622369550837902358414907036271432665)
def q11EdgeS000G033082F00LogH3 : Rat := ((2582323902890489547950234457102226002225277276574735 : Rat) / 18066159890317910091020803664457510301887632938866453)
def q11EdgeS000G033082F00LogH4 : Rat := ((56197159286504373447682772 : Rat) / 505477119609564396440786739)
def q11EdgeS000G033082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F00LogP1 : Rat := ((3670542826851414671089 : Rat) / 5105829491005700974149361)
def q11EdgeS000G033082F00LogP2 : Rat := ((13472884643750374302558664057173590052445921 : Rat) / 26069494791223535484878504566316753682377536708321)
def q11EdgeS000G033082F00LogP3 : Rat := ((49452800086114513778650221675436197533036037544993312088174677969 : Rat) / 133106395320648636967869319782177554430114465330317702136322774864945532881)
def q11EdgeS000G033082F00LogP4 : Rat := ((181518620623804650284451982758920672313772774243436565021182979504231171603354629538241 : Rat) / 679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041)
def q11EdgeS000G033082F00LogP5 : Rat := ((666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449 : Rat) / 3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801)
def q11EdgeS000G033082F00LogP6 : Rat := ((2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961 : Rat) / 17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161)
theorem q11EdgeS000G033082F00LogH6_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 6 0 = q11EdgeS000G033082F00LogH6 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082F00LogH5_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 5 1 = q11EdgeS000G033082F00LogH5 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3670542826851414671089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5105829491005700974149361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH6)) = q11EdgeS000G033082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 5 0 q11EdgeS000G033082F00LogH6 q11EdgeS000G033082F00LogH5 q11EdgeS000G033082F00LogH6_exact hBridge32
theorem q11EdgeS000G033082F00LogH4_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 4 2 = q11EdgeS000G033082F00LogH4 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH4 = N3.frac (56197159286504373447682772) (505477119609564396440786739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56164124401062710715642971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3670542826851414671089 : Int) * (1 : Int) * (56164124401062710715642971 : Int) = (3670542826851414671089 : Int) * 5105829491005700974149361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH5) = N3.frac (3670542826851414671089) (56164124401062710715642971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56164124401062710715642971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505477119609564396440786739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56164124401062710715642971 + (3670542826851414671089 : Int) * 9) * (505477119609564396440786739 : Int) = (56197159286504373447682772 : Int) * 9 * 56164124401062710715642971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH5)) = N3.frac (56197159286504373447682772) (505477119609564396440786739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505477119609564396440786739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505477119609564396440786739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56197159286504373447682772 : Int) * 505477119609564396440786739 = (56197159286504373447682772 : Int) * 505477119609564396440786739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH5)) = q11EdgeS000G033082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 4 1 q11EdgeS000G033082F00LogH5 q11EdgeS000G033082F00LogH4 q11EdgeS000G033082F00LogH5_exact hBridge32
theorem q11EdgeS000G033082F00LogH3_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 3 3 = q11EdgeS000G033082F00LogH3 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH3 = N3.frac (2582323902890489547950234457102226002225277276574735) (18066159890317910091020803664457510301887632938866453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F00LogH4 = N3.frac (56197159286504373447682772) (505477119609564396440786739) := rfl
  have hInt19 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505477119609564396440786739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2580879984331130013002971952065358614555376134123779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3670542826851414671089 : Int) * (56197159286504373447682772 : Int) * (2580879984331130013002971952065358614555376134123779 : Int) = (206274079908504992466072148123912524271591778708 : Int) * 5105829491005700974149361 * 505477119609564396440786739 := rfl
  have hBridge23 : ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH4) = N3.frac (206274079908504992466072148123912524271591778708) (2580879984331130013002971952065358614555376134123779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2580879984331130013002971952065358614555376134123779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18066159890317910091020803664457510301887632938866453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2580879984331130013002971952065358614555376134123779 + (206274079908504992466072148123912524271591778708 : Int) * 7) * (18066159890317910091020803664457510301887632938866453 : Int) = (2582323902890489547950234457102226002225277276574735 : Int) * 7 * 2580879984331130013002971952065358614555376134123779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH4)) = N3.frac (2582323902890489547950234457102226002225277276574735) (18066159890317910091020803664457510301887632938866453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18066159890317910091020803664457510301887632938866453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18066159890317910091020803664457510301887632938866453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2582323902890489547950234457102226002225277276574735 : Int) * 18066159890317910091020803664457510301887632938866453 = (2582323902890489547950234457102226002225277276574735 : Int) * 18066159890317910091020803664457510301887632938866453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH4)) = q11EdgeS000G033082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 3 2 q11EdgeS000G033082F00LogH4 q11EdgeS000G033082F00LogH3 q11EdgeS000G033082F00LogH4_exact hBridge32
theorem q11EdgeS000G033082F00LogH2_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 2 4 = q11EdgeS000G033082F00LogH2 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH2 = N3.frac (92290124609601313596384846034180989327896988362785800526679772049830015968608) (461213659786047527093667193045245226100346622369550837902358414907036271432665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F00LogH3 = N3.frac (2582323902890489547950234457102226002225277276574735) (18066159890317910091020803664457510301887632938866453) := rfl
  have hInt19 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18066159890317910091020803664457510301887632938866453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92242731957209505418733438609049045220069324473910167580471682981407254286533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3670542826851414671089 : Int) * (2582323902890489547950234457102226002225277276574735 : Int) * (92242731957209505418733438609049045220069324473910167580471682981407254286533 : Int) = (9478530478361635530281485026388821565532777775126589241617813684552336415 : Int) * 5105829491005700974149361 * 18066159890317910091020803664457510301887632938866453 := rfl
  have hBridge23 : ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH3) = N3.frac (9478530478361635530281485026388821565532777775126589241617813684552336415) (92242731957209505418733438609049045220069324473910167580471682981407254286533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92242731957209505418733438609049045220069324473910167580471682981407254286533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461213659786047527093667193045245226100346622369550837902358414907036271432665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92242731957209505418733438609049045220069324473910167580471682981407254286533 + (9478530478361635530281485026388821565532777775126589241617813684552336415 : Int) * 5) * (461213659786047527093667193045245226100346622369550837902358414907036271432665 : Int) = (92290124609601313596384846034180989327896988362785800526679772049830015968608 : Int) * 5 * 92242731957209505418733438609049045220069324473910167580471682981407254286533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH3)) = N3.frac (92290124609601313596384846034180989327896988362785800526679772049830015968608) (461213659786047527093667193045245226100346622369550837902358414907036271432665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461213659786047527093667193045245226100346622369550837902358414907036271432665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461213659786047527093667193045245226100346622369550837902358414907036271432665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92290124609601313596384846034180989327896988362785800526679772049830015968608 : Int) * 461213659786047527093667193045245226100346622369550837902358414907036271432665 = (92290124609601313596384846034180989327896988362785800526679772049830015968608 : Int) * 461213659786047527093667193045245226100346622369550837902358414907036271432665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH3)) = q11EdgeS000G033082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 2 3 q11EdgeS000G033082F00LogH3 q11EdgeS000G033082F00LogH2 q11EdgeS000G033082F00LogH3_exact hBridge32
theorem q11EdgeS000G033082F00LogH1_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 1 5 = q11EdgeS000G033082F00LogH1 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH1 = N3.frac (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467) (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F00LogH2 = N3.frac (92290124609601313596384846034180989327896988362785800526679772049830015968608) (461213659786047527093667193045245226100346622369550837902358414907036271432665) := rfl
  have hInt19 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (461213659786047527093667193045245226100346622369550837902358414907036271432665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3670542826851414671089 : Int) * (92290124609601313596384846034180989327896988362785800526679772049830015968608 : Int) * (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) = (338754854874995318430633183092965928548750965382136939016846391860001500722075053970479998069174112 : Int) * 5105829491005700974149361 * 461213659786047527093667193045245226100346622369550837902358414907036271432665 := rfl
  have hBridge23 : ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH2) = N3.frac (338754854874995318430633183092965928548750965382136939016846391860001500722075053970479998069174112) (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 + (338754854874995318430633183092965928548750965382136939016846391860001500722075053970479998069174112 : Int) * 3) * (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) = (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467 : Int) * 3 * 2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH2)) = N3.frac (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467) (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467 : Int) * 2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 = (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467 : Int) * 2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH2)) = q11EdgeS000G033082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 1 4 q11EdgeS000G033082F00LogH2 q11EdgeS000G033082F00LogH1 q11EdgeS000G033082F00LogH2_exact hBridge32
theorem q11EdgeS000G033082F00LogH0_exact : hsum (q11EdgeS000G033082F00LogY ^ 2) 0 6 = q11EdgeS000G033082F00LogH0 := by
  have hBridge1 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt2 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge6 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge8 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F00LogH0 = N3.frac (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028) (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F00LogH1 = N3.frac (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467) (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065) := rfl
  have hInt19 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3670542826851414671089 : Int) * (785298190118298855756510603030970402487400037396964149701121070680745955050582794764950283482457266467 : Int) * (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) = (2882470638678120356567427207022396796018413474373862124171742521389555555687649983088077747845762352958670878772498834072563 : Int) * 5105829491005700974149361 * 2354878305790271581314239909543632309676553859294746038286312672866657860649582159132939410453164277065 := rfl
  have hBridge23 : ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH1) = N3.frac (2882470638678120356567427207022396796018413474373862124171742521389555555687649983088077747845762352958670878772498834072563) (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 + (2882470638678120356567427207022396796018413474373862124171742521389555555687649983088077747845762352958670878772498834072563 : Int) * 1) * (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) = (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028 : Int) * 1 * 12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH1)) = N3.frac (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028) (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028 : Int) * 12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 = (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028 : Int) * 12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F00LogY ^ 2) * q11EdgeS000G033082F00LogH1)) = q11EdgeS000G033082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 0 5 q11EdgeS000G033082F00LogH1 q11EdgeS000G033082F00LogH0 q11EdgeS000G033082F00LogH1_exact hBridge32
theorem q11EdgeS000G033082F00LogP0_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F00LogP0 := by
  have hBridge1 : q11EdgeS000G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082F00LogP1_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F00LogP1 := by
  have hBridge1 : q11EdgeS000G033082F00LogP1 = N3.frac (3670542826851414671089) (5105829491005700974149361) := rfl
  have hBridge2 : q11EdgeS000G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt4 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge8 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge10 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3670542826851414671089 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 1 * 5105829491005700974149361 := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogP0 * (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3670542826851414671089 : Int) * 5105829491005700974149361 = (3670542826851414671089 : Int) * 5105829491005700974149361 := rfl
  have hBridge19 : (q11EdgeS000G033082F00LogP0 * (q11EdgeS000G033082F00LogY ^ 2)) = q11EdgeS000G033082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 0 q11EdgeS000G033082F00LogP0 q11EdgeS000G033082F00LogP1 q11EdgeS000G033082F00LogP0_exact hBridge19
theorem q11EdgeS000G033082F00LogP2_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F00LogP2 := by
  have hBridge1 : q11EdgeS000G033082F00LogP2 = N3.frac (13472884643750374302558664057173590052445921) (26069494791223535484878504566316753682377536708321) := rfl
  have hBridge2 : q11EdgeS000G033082F00LogP1 = N3.frac (3670542826851414671089) (5105829491005700974149361) := rfl
  have hBridge3 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt4 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge8 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge10 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge9.trans hBridge8
  have hInt11 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26069494791223535484878504566316753682377536708321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3670542826851414671089 : Int) * (3670542826851414671089 : Int) * (26069494791223535484878504566316753682377536708321 : Int) = (13472884643750374302558664057173590052445921 : Int) * 5105829491005700974149361 * 5105829491005700974149361 := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogP1 * (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (13472884643750374302558664057173590052445921) (26069494791223535484878504566316753682377536708321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26069494791223535484878504566316753682377536708321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26069494791223535484878504566316753682377536708321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13472884643750374302558664057173590052445921 : Int) * 26069494791223535484878504566316753682377536708321 = (13472884643750374302558664057173590052445921 : Int) * 26069494791223535484878504566316753682377536708321 := rfl
  have hBridge19 : (q11EdgeS000G033082F00LogP1 * (q11EdgeS000G033082F00LogY ^ 2)) = q11EdgeS000G033082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 1 q11EdgeS000G033082F00LogP1 q11EdgeS000G033082F00LogP2 q11EdgeS000G033082F00LogP1_exact hBridge19
theorem q11EdgeS000G033082F00LogP3_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F00LogP3 := by
  have hBridge1 : q11EdgeS000G033082F00LogP3 = N3.frac (49452800086114513778650221675436197533036037544993312088174677969) (133106395320648636967869319782177554430114465330317702136322774864945532881) := rfl
  have hBridge2 : q11EdgeS000G033082F00LogP2 = N3.frac (13472884643750374302558664057173590052445921) (26069494791223535484878504566316753682377536708321) := rfl
  have hBridge3 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt4 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge8 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge10 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge9.trans hBridge8
  have hInt11 : (26069494791223535484878504566316753682377536708321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133106395320648636967869319782177554430114465330317702136322774864945532881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13472884643750374302558664057173590052445921 : Int) * (3670542826851414671089 : Int) * (133106395320648636967869319782177554430114465330317702136322774864945532881 : Int) = (49452800086114513778650221675436197533036037544993312088174677969 : Int) * 26069494791223535484878504566316753682377536708321 * 5105829491005700974149361 := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogP2 * (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (49452800086114513778650221675436197533036037544993312088174677969) (133106395320648636967869319782177554430114465330317702136322774864945532881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133106395320648636967869319782177554430114465330317702136322774864945532881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133106395320648636967869319782177554430114465330317702136322774864945532881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49452800086114513778650221675436197533036037544993312088174677969 : Int) * 133106395320648636967869319782177554430114465330317702136322774864945532881 = (49452800086114513778650221675436197533036037544993312088174677969 : Int) * 133106395320648636967869319782177554430114465330317702136322774864945532881 := rfl
  have hBridge19 : (q11EdgeS000G033082F00LogP2 * (q11EdgeS000G033082F00LogY ^ 2)) = q11EdgeS000G033082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 2 q11EdgeS000G033082F00LogP2 q11EdgeS000G033082F00LogP3 q11EdgeS000G033082F00LogP2_exact hBridge19
theorem q11EdgeS000G033082F00LogP4_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F00LogP4 := by
  have hBridge1 : q11EdgeS000G033082F00LogP4 = N3.frac (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241) (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041) := rfl
  have hBridge2 : q11EdgeS000G033082F00LogP3 = N3.frac (49452800086114513778650221675436197533036037544993312088174677969) (133106395320648636967869319782177554430114465330317702136322774864945532881) := rfl
  have hBridge3 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt4 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge8 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge10 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge9.trans hBridge8
  have hInt11 : (133106395320648636967869319782177554430114465330317702136322774864945532881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49452800086114513778650221675436197533036037544993312088174677969 : Int) * (3670542826851414671089 : Int) * (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 : Int) = (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241 : Int) * 133106395320648636967869319782177554430114465330317702136322774864945532881 * 5105829491005700974149361 := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogP3 * (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241) (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241 : Int) * 679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 = (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241 : Int) * 679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 := rfl
  have hBridge19 : (q11EdgeS000G033082F00LogP3 * (q11EdgeS000G033082F00LogY ^ 2)) = q11EdgeS000G033082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 3 q11EdgeS000G033082F00LogP3 q11EdgeS000G033082F00LogP4 q11EdgeS000G033082F00LogP3_exact hBridge19
theorem q11EdgeS000G033082F00LogP5_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F00LogP5 := by
  have hBridge1 : q11EdgeS000G033082F00LogP5 = N3.frac (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449) (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801) := rfl
  have hBridge2 : q11EdgeS000G033082F00LogP4 = N3.frac (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241) (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041) := rfl
  have hBridge3 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt4 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge8 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge10 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge9.trans hBridge8
  have hInt11 : (679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181518620623804650284451982758920672313772774243436565021182979504231171603354629538241 : Int) * (3670542826851414671089 : Int) * (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 : Int) = (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449 : Int) * 679618558669631047998337636231928516501169944962408669058098895488212946796416207541973855830639041 * 5105829491005700974149361 := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogP4 * (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449) (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449 : Int) * 3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 = (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449 : Int) * 3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 := rfl
  have hBridge19 : (q11EdgeS000G033082F00LogP4 * (q11EdgeS000G033082F00LogY ^ 2)) = q11EdgeS000G033082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 4 q11EdgeS000G033082F00LogP4 q11EdgeS000G033082F00LogP5 q11EdgeS000G033082F00LogP4_exact hBridge19
theorem q11EdgeS000G033082F00LogP6_exact : (q11EdgeS000G033082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F00LogP6 := by
  have hBridge1 : q11EdgeS000G033082F00LogP6 = N3.frac (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961) (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161) := rfl
  have hBridge2 : q11EdgeS000G033082F00LogP5 = N3.frac (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449) (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801) := rfl
  have hBridge3 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hInt4 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge8 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge10 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge9.trans hBridge8
  have hInt11 : (3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (666271870870669420601979692982957316455715820492037256511744317277107232386548264239969493886392904962614449 : Int) * (3670542826851414671089 : Int) * (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 : Int) = (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961 : Int) * 3470016479490190418793550370783896773223013031119581884849843899927449654152949574023351459489894034949205109656846011802801 * 5105829491005700974149361 := rfl
  have hBridge15 : (q11EdgeS000G033082F00LogP5 * (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961) (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961 : Int) * 17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 = (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961 : Int) * 17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 := rfl
  have hBridge19 : (q11EdgeS000G033082F00LogP5 * (q11EdgeS000G033082F00LogY ^ 2)) = q11EdgeS000G033082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00LogY ^ 2) 5 q11EdgeS000G033082F00LogP5 q11EdgeS000G033082F00LogP6 q11EdgeS000G033082F00LogP5_exact hBridge19
def q11EdgeS000G033082F00LogPositive : QI := ⟨((1172672439317 : Rat) / 549755813888), ((586336219659 : Rat) / 274877906944)⟩
theorem q11EdgeS000G033082F00LogPositive_exact : logPos q11EdgeS000G033082F00LogArgument q11EdgeS000G033082F00LogK = q11EdgeS000G033082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082F00LogArgument q11EdgeS000G033082F00LogK q11EdgeS000G033082F00LogDown q11EdgeS000G033082F00LogUp q11EdgeS000G033082F00LogY q11EdgeS000G033082F00LogH0 q11EdgeS000G033082F00LogP6 q11EdgeS000G033082F00LogPositive
    q11EdgeS000G033082F00LogDown_exact q11EdgeS000G033082F00LogUp_exact q11EdgeS000G033082F00LogY_exact q11EdgeS000G033082F00LogH0_exact q11EdgeS000G033082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00LogDown = N3.frac (1160096632743) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082F00LogUp = N3.frac (145012079093) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G033082F00LogY = N3.frac (60585004967) (2259608260519) := rfl
  have hBridge7 : q11EdgeS000G033082F00LogH0 = N3.frac (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028) (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465) := rfl
  have hBridge8 : q11EdgeS000G033082F00LogP6 = N3.frac (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961) (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160096632743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160096632742 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259608260519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259608260518 rfl
  have hInt15 : (0 : Int) * 2259608260519 ≤ (60585004967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60585004967 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G033082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60585004967 : Int) * (12026489572072187921476219461973224716013758566303725093128880855770002607195657923974000884880328593451954375839743929730778028 : Int) * (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) = (728624930459567209705194162076029887040700727179849983597815784217976818566551885264797751989337103034878779536108270778747285799154465076 : Int) * 2259608260519 * 12023607101433509801119652034766202319217740152829351231004709113248613051639970273990912807132482831098995704960971430896705465 := rfl
  have hBridge21 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0) = N3.frac (728624930459567209705194162076029887040700727179849983597815784217976818566551885264797751989337103034878779536108270778747285799154465076) (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (728624930459567209705194162076029887040700727179849983597815784217976818566551885264797751989337103034878779536108270778747285799154465076 : Int) * (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) = (1457249860919134419410388324152059774081401454359699967195631568435953637133103770529595503978674206069757559072216541557494571598308930152 : Int) * 1 * 27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) = N3.frac (1457249860919134419410388324152059774081401454359699967195631568435953637133103770529595503978674206069757559072216541557494571598308930152) (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40034185623286581071415483067151638450590432907363353024469457117988535992916932543389193192734978623825323508019788350439471514704804276854332578286308600983559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60585004967 : Int) * (2445579436357207661401376848275361258864081256474420514552186555424234517229312704540548447149447823532501275492260490936853964961 : Int) * (40034185623286581071415483067151638450590432907363353024469457117988535992916932543389193192734978623825323508019788350439471514704804276854332578286308600983559 : Int) = (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * 2259608260519 * 17717312475256793359729180363968130405794751886221143834693135467553477028472483086786014169860149683497751872390683829713344474623038638797052160161 := rfl
  have hBridge31 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) = N3.frac (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287) (40034185623286581071415483067151638450590432907363353024469457117988535992916932543389193192734978623825323508019788350439471514704804276854332578286308600983559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259608260519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60585004967 : Int) * (60585004967 : Int) * (5105829491005700974149361 : Int) = (3670542826851414671089 : Int) * 2259608260519 * 2259608260519 := rfl
  have hBridge36 : (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) = N3.frac (3670542826851414671089) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G033082F00LogY ^ 2) = (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogY) := pow_two q11EdgeS000G033082F00LogY
  have hBridge38 : (q11EdgeS000G033082F00LogY ^ 2) = N3.frac (3670542826851414671089) (5105829491005700974149361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5105829491005700974149361 - (3670542826851414671089 : Int) * 1) * (5105829491005700974149361 : Int) = (5102158948178849559478272 : Int) * 1 * 5105829491005700974149361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2)) = N3.frac (5102158948178849559478272) (5105829491005700974149361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40034185623286581071415483067151638450590432907363353024469457117988535992916932543389193192734978623825323508019788350439471514704804276854332578286308600983559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5105829491005700974149361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40005405345150138987071532785396826776694100708759799249421054725185773648113442146582397823682375341607588778650711378965070893609728447536631155292549119213568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5102158948178849559478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * 5105829491005700974149361 * (40005405345150138987071532785396826776694100708759799249421054725185773648113442146582397823682375341607588778650711378965070893609728447536631155292549119213568 : Int) = (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * 40034185623286581071415483067151638450590432907363353024469457117988535992916932543389193192734978623825323508019788350439471514704804276854332578286308600983559 * (5102158948178849559478272 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))) = N3.frac (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287) (40005405345150138987071532785396826776694100708759799249421054725185773648113442146582397823682375341607588778650711378965070893609728447536631155292549119213568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40005405345150138987071532785396826776694100708759799249421054725185773648113442146582397823682375341607588778650711378965070893609728447536631155292549119213568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * (20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 : Int) = (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * 1 * 40005405345150138987071532785396826776694100708759799249421054725185773648113442146582397823682375341607588778650711378965070893609728447536631155292549119213568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2)))) = N3.frac (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287) (20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G033082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G033082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G033082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G033082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((145012079093 : Int) * 1099511627776 - (1160096632743 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G033082F00LogUp - q11EdgeS000G033082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160096632743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160096632743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160096632743 : Int) = (1 : Int) * 1099511627776 * (1160096632743 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G033082F00LogUp - q11EdgeS000G033082F00LogDown) / q11EdgeS000G033082F00LogDown) = N3.frac (1) (1160096632743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1457249860919134419410388324152059774081401454359699967195631568435953637133103770529595503978674206069757559072216541557494571598308930152 : Int) * 20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 - (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * 27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335) * (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) = (1239186736270157612842978581358433790997793117008339358274965151313481306888382189275679586457743635430165404260759274156666070010212667798840655068306452817989739 : Int) * 27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 * 20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) = N3.frac (1239186736270157612842978581358433790997793117008339358274965151313481306888382189275679586457743635430165404260759274156666070010212667798840655068306452817989739) (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G033082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1239186736270157612842978581358433790997793117008339358274965151313481306888382189275679586457743635430165404260759274156666070010212667798840655068306452817989739 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520) * (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 : Int) = (4699781180037744561647372047813932368913851491323436222162095121829888726599570099721478984884654743671357948318223020696091039010145418884231082327388903675773297682073078716027 : Int) * 23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogK : Rat) * L2.lo)) = N3.frac (4699781180037744561647372047813932368913851491323436222162095121829888726599570099721478984884654743671357948318223020696091039010145418884231082327388903675773297682073078716027) (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1457249860919134419410388324152059774081401454359699967195631568435953637133103770529595503978674206069757559072216541557494571598308930152 : Int) * 20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 + (148165442298894486552252870533401567251999735701394367782590918241087869018510757282585331123453433380023929261632437213467155950515828961287 : Int) * 27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335) * (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) = (1239186736270157613185240753068880054933497247940496978627084540783702296466167210412592563890503484752937519155936705264521346604583597761949785313998017718562709 : Int) * 27168641927634068673044914572864617335379221391540871551337842100085285514805513551065474316137628866361234161974712793752959048136531036335 * 20002702672575069493535766392698413388347050354379899624710527362592886824056721073291198911841187670803794389325355689482535446804864223768315577646274559606784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) = N3.frac (1239186736270157613185240753068880054933497247940496978627084540783702296466167210412592563890503484752937519155936705264521346604583597761949785313998017718562709) (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160096632743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1239186736270157613185240753068880054933497247940496978627084540783702296466167210412592563890503484752937519155936705264521346604583597761949785313998017718562709 : Int) * 1160096632743 + (1 : Int) * 23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520) * (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) = (1239186736290072438325451564564328976504410074050962415578058263127865763878148566802465580125564568595930855649335242693492757075523203473305295166831777752723349 : Int) * 23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 * 1160096632743 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogUp - q11EdgeS000G033082F00LogDown) / q11EdgeS000G033082F00LogDown)) = N3.frac (1239186736290072438325451564564328976504410074050962415578058263127865763878148566802465580125564568595930855649335242693492757075523203473305295166831777752723349) (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G033082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1239186736290072438325451564564328976504410074050962415578058263127865763878148566802465580125564568595930855649335242693492757075523203473305295166831777752723349 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520) * (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 : Int) = (4699781180039643787411816622929743507191069202542587057170117014500740511228379871720663626390199165028009202554263678103485623153242618623546270298666539199578040826732535097733 : Int) * 23103121586824205265033810183566667463540843159308784066540659103794784281785512839651334743176571759778382519670785821352328441059618178452404492181447116345835520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogUp - q11EdgeS000G033082F00LogDown) / q11EdgeS000G033082F00LogDown)) + ((q11EdgeS000G033082F00LogK : Rat) * L2.hi)) = N3.frac (4699781180039643787411816622929743507191069202542587057170117014500740511228379871720663626390199165028009202554263678103485623153242618623546270298666539199578040826732535097733) (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345344878634 : Int) * 2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 ≤ (4699781180037744561647372047813932368913851491323436222162095121829888726599570099721478984884654743671357948318223020696091039010145418884231082327388903675773297682073078716027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365366619590012761093357212685808769261638964487875363841623601908949379545756971789314710766498723037753484096391758422973377837186169159615244965923667603578513246626829565952 rfl
  have hInt114 : (4699781180037744561647372047813932368913851491323436222162095121829888726599570099721478984884654743671357948318223020696091039010145418884231082327388903675773297682073078716027 : Int) * 1099511627776 < ((2345344878634 : Int)+1) * 2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1837918749026492410208847890574867372814933755020179757250281906494331286975841161264592182312932024926951269747944352774720298258739941914108022797352157548421486753373170434047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogK : Rat) * L2.lo))) = N3.frac (2345344878634) 1099511627776 := root129_rdn_cert (2345344878634 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345344878636 : Int)-1) * 2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 < (4699781180039643787411816622929743507191069202542587057170117014500740511228379871720663626390199165028009202554263678103485623153242618623546270298666539199578040826732535097733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250302062752080319909360471200198626090698309119577471122327999162877069303089765275565872614706764494127281573626837528679901303105247904780146405643374225674440687462077431807 rfl
  have hInt118 : (4699781180039643787411816622929743507191069202542587057170117014500740511228379871720663626390199165028009202554263678103485623153242618623546270298666539199578040826732535097733 : Int) * 1099511627776 ≤ (2345344878636 : Int) * 2203285368616505171302205103260676142076572719508055121091905508403280666521598133053906893079430747964704753844336111197693676095926111073723267763275825152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1952983305864424851392844632060477515985874410388477649969577509240403597218508367778341020464723983470577472270709273669013774792820863168943121357632450926325559312537922568192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogUp - q11EdgeS000G033082F00LogDown) / q11EdgeS000G033082F00LogDown)) + ((q11EdgeS000G033082F00LogK : Rat) * L2.hi))) = N3.frac (2345344878636) 1099511627776 := root129_rup_cert (2345344878636 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G033082F00LogPositive.lo = N3.frac (1172672439317) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G033082F00LogPositive.hi = N3.frac (586336219659) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345344878634 : Int) * 549755813888 = (1172672439317 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogK : Rat) * L2.lo))) = q11EdgeS000G033082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345344878636 : Int) * 274877906944 = (586336219659 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F00LogY * q11EdgeS000G033082F00LogP6) / ((1 : Rat) - (q11EdgeS000G033082F00LogY ^ 2))))) + ((q11EdgeS000G033082F00LogUp - q11EdgeS000G033082F00LogDown) / q11EdgeS000G033082F00LogDown)) + ((q11EdgeS000G033082F00LogK : Rat) * L2.hi))) = q11EdgeS000G033082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G033082F00LogValue : QI := ⟨((1172672439317 : Rat) / 549755813888), ((586336219659 : Rat) / 274877906944)⟩
theorem q11EdgeS000G033082F00LogValue_exact : logI q11EdgeS000G033082F00LogArgument = q11EdgeS000G033082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082F00LogArgument q11EdgeS000G033082F00LogK q11EdgeS000G033082F00LogPositive q11EdgeS000G033082F00LogValue q11EdgeS000G033082F00LogK_exact q11EdgeS000G033082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00LogArgument = N3.frac (13206199394889274571017623538717543999597321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (13206199394889274571017623538717543999597321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13206199394889274571017623538717543999597320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F00LogPositive.lo = N3.frac (1172672439317) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082F00LogPositive.hi = N3.frac (586336219659) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G033082F00LogValue.lo = N3.frac (1172672439317) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082F00LogValue.hi = N3.frac (586336219659) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172672439317 : Int) * 549755813888 = (1172672439317 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082F00LogPositive.lo = q11EdgeS000G033082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (586336219659 : Int) * 274877906944 = (586336219659 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G033082F00LogPositive.hi = q11EdgeS000G033082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082F00AtanMagnitude : Rat := ((3633288795521720148861 : Rat) / 73565774825000000000)
def q11EdgeS000G033082F00AtanReduced : Rat := ((73565774825000000000 : Rat) / 3633288795521720148861)
def q11EdgeS000G033082F00AtanRatio : Rat := ((73565774825000000000 : Rat) / 3633288795521720148861)
def q11EdgeS000G033082F00AtanDown : Rat := ((2782823957 : Rat) / 137438953472)
def q11EdgeS000G033082F00AtanUp : Rat := ((22262591657 : Rat) / 1099511627776)
def q11EdgeS000G033082F00AtanIndex : Nat := 0
theorem q11EdgeS000G033082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082F00AtanArgument = q11EdgeS000G033082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082F00AtanArgument = N3.frac (3633288795521720148861) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (3633288795521720148861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633288795521720148861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082F00AtanMagnitude = N3.frac (3633288795521720148861) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633288795521720148861 : Int) * 73565774825000000000 = (3633288795521720148861 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082F00AtanArgument = q11EdgeS000G033082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082F00AtanMagnitude = q11EdgeS000G033082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G033082F00AtanMagnitude = N3.frac (3633288795521720148861) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (3633288795521720148861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3559723020696720148860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (3633288795521720148861 : Int) = (73565774825000000000 : Int) * 1 * (3633288795521720148861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082F00AtanMagnitude) = N3.frac (73565774825000000000) (3633288795521720148861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082F00AtanReduced = N3.frac (73565774825000000000) (3633288795521720148861) := rfl
  have hInt14 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 3633288795521720148861 = (73565774825000000000 : Int) * 3633288795521720148861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082F00AtanMagnitude) = q11EdgeS000G033082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082F00AtanIndex_exact : atIdx q11EdgeS000G033082F00AtanReduced = q11EdgeS000G033082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G033082F00AtanReduced = N3.frac (73565774825000000000) (3633288795521720148861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633288795521720148861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633288795521720148860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 3633288795521720148861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3044762596921720148860 rfl
  have hBridge13 : q11EdgeS000G033082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082F00AtanIndex]
theorem q11EdgeS000G033082F00AtanRatio_exact : (q11EdgeS000G033082F00AtanReduced - (q11EdgeS000G033082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082F00AtanReduced * ((q11EdgeS000G033082F00AtanIndex : Rat) / 4)) = q11EdgeS000G033082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G033082F00AtanReduced = N3.frac (73565774825000000000) (3633288795521720148861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 3633288795521720148861) * (3633288795521720148861 : Int) = (73565774825000000000 : Int) * 3633288795521720148861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082F00AtanReduced - ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (3633288795521720148861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633288795521720148861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082F00AtanReduced * ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082F00AtanReduced * ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (3633288795521720148861 : Int) = (73565774825000000000 : Int) * 3633288795521720148861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F00AtanReduced - ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F00AtanReduced * ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (3633288795521720148861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082F00AtanRatio = N3.frac (73565774825000000000) (3633288795521720148861) := rfl
  have hInt35 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633288795521720148861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 3633288795521720148861 = (73565774825000000000 : Int) * 3633288795521720148861 := rfl
  have hBridge38 : ((q11EdgeS000G033082F00AtanReduced - ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F00AtanReduced * ((q11EdgeS000G033082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082F00AtanDown_exact : rdn q11EdgeS000G033082F00AtanRatio = q11EdgeS000G033082F00AtanDown := by
  have hBridge1 : q11EdgeS000G033082F00AtanRatio = N3.frac (73565774825000000000) (3633288795521720148861) := rfl
  have hInt2 : 0 < (3633288795521720148861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22262591656 : Int) * 3633288795521720148861 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3418294386400023496184 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((22262591656 : Int)+1) * 3633288795521720148861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214994409121696652676 rfl
  have hBridge5 : (rdn q11EdgeS000G033082F00AtanRatio) = N3.frac (22262591656) 1099511627776 := root129_rdn_cert (22262591656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22262591656 : Int) * 137438953472 = (2782823957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082F00AtanRatio) = q11EdgeS000G033082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082F00AtanUp_exact : rup q11EdgeS000G033082F00AtanRatio = q11EdgeS000G033082F00AtanUp := by
  have hBridge1 : q11EdgeS000G033082F00AtanRatio = N3.frac (73565774825000000000) (3633288795521720148861) := rfl
  have hInt2 : 0 < (3633288795521720148861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22262591657 : Int)-1) * 3633288795521720148861 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3418294386400023496183 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (22262591657 : Int) * 3633288795521720148861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214994409121696652677 rfl
  have hBridge5 : (rup q11EdgeS000G033082F00AtanRatio) = N3.frac (22262591657) 1099511627776 := root129_rup_cert (22262591657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F00AtanUp = N3.frac (22262591657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22262591657 : Int) * 1099511627776 = (22262591657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082F00AtanRatio) = q11EdgeS000G033082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082F00AtanH0 : Rat := ((8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G033082F00AtanH1 : Rat := ((147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G033082F00AtanH2 : Rat := ((4669443416783281813494275620980619739033460466523407081596673363742797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G033082F00AtanH3 : Rat := ((35313120452003680697521800802271466715002616975 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G033082F00AtanH4 : Rat := ((207714428263683511161983 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G033082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F00AtanP1 : Rat := ((7744109175653137849 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G033082F00AtanP2 : Rat := ((59971226924435122243387918199796346801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G033082F00AtanP3 : Rat := ((464423728700694540012583401697290811758708937362663171049 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G033082F00AtanP4 : Rat := ((3596548058822092131371982933206563503901487237904247227721280831025462933601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G033082F00AtanP5 : Rat := ((27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G033082F00AtanP6 : Rat := ((215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G033082F00AtanH6_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 6 0 = q11EdgeS000G033082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082F00AtanH5_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 5 1 = q11EdgeS000G033082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7744109175653137849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH6)) = q11EdgeS000G033082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F00AtanDown ^ 2) 5 0 q11EdgeS000G033082F00AtanH6 q11EdgeS000G033082F00AtanH5 q11EdgeS000G033082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b483a3aca8ce22ff : q11EdgeS000G033082F00AtanH4 = N3.frac (207714428263683511161983) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanH4_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 4 2 = q11EdgeS000G033082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH4 = N3.frac (207714428263683511161983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b483a3aca8ce22ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7744109175653137849 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-7744109175653137849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH5) = N3.frac (-7744109175653137849) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-7744109175653137849 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207714428263683511161983 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH5)) = N3.frac (207714428263683511161983) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207714428263683511161983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207714428263683511161983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH5)) = q11EdgeS000G033082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F00AtanDown ^ 2) 4 1 q11EdgeS000G033082F00AtanH5 q11EdgeS000G033082F00AtanH4 q11EdgeS000G033082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb3e8a3aa5fc3726 : q11EdgeS000G033082F00AtanH3 = N3.frac (35313120452003680697521800802271466715002616975) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanH3_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 3 3 = q11EdgeS000G033082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH3 = N3.frac (35313120452003680697521800802271466715002616975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bb3e8a3aa5fc3726
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F00AtanH4 = N3.frac (207714428263683511161983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b483a3aca8ce22ff
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7744109175653137849 : Int) * (207714428263683511161983 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-1608563209832336952968134514791130067194567 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH4) = N3.frac (-1608563209832336952968134514791130067194567) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-1608563209832336952968134514791130067194567 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35313120452003680697521800802271466715002616975 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH4)) = N3.frac (35313120452003680697521800802271466715002616975) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35313120452003680697521800802271466715002616975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35313120452003680697521800802271466715002616975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH4)) = q11EdgeS000G033082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F00AtanDown ^ 2) 3 2 q11EdgeS000G033082F00AtanH4 q11EdgeS000G033082F00AtanH3 q11EdgeS000G033082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_730ae03f43598841 : q11EdgeS000G033082F00AtanH2 = N3.frac (4669443416783281813494275620980619739033460466523407081596673363742797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanH2_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 2 4 = q11EdgeS000G033082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH2 = N3.frac (4669443416783281813494275620980619739033460466523407081596673363742797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_730ae03f43598841
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F00AtanH3 = N3.frac (35313120452003680697521800802271466715002616975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bb3e8a3aa5fc3726
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7744109175653137849 : Int) * (35313120452003680697521800802271466715002616975 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-273468660113306186356948569106255034834960936349420150905422386775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH3) = N3.frac (-273468660113306186356948569106255034834960936349420150905422386775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-273468660113306186356948569106255034834960936349420150905422386775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4669443416783281813494275620980619739033460466523407081596673363742797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH3)) = N3.frac (4669443416783281813494275620980619739033460466523407081596673363742797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4669443416783281813494275620980619739033460466523407081596673363742797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4669443416783281813494275620980619739033460466523407081596673363742797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH3)) = q11EdgeS000G033082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F00AtanDown ^ 2) 2 3 q11EdgeS000G033082F00AtanH3 q11EdgeS000G033082F00AtanH2 q11EdgeS000G033082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_896f1b852cd2b8a8 : q11EdgeS000G033082F00AtanH1 = N3.frac (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanH1_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 1 5 = q11EdgeS000G033082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH1 = N3.frac (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_896f1b852cd2b8a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F00AtanH2 = N3.frac (4669443416783281813494275620980619739033460466523407081596673363742797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_730ae03f43598841
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7744109175653137849 : Int) * (4669443416783281813494275620980619739033460466523407081596673363742797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-36160679609104551907756701829241310171135548077842952840984406455064125314213040021823653 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH2) = N3.frac (-36160679609104551907756701829241310171135548077842952840984406455064125314213040021823653) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-36160679609104551907756701829241310171135548077842952840984406455064125314213040021823653 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH2)) = N3.frac (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH2)) = q11EdgeS000G033082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F00AtanDown ^ 2) 1 4 q11EdgeS000G033082F00AtanH2 q11EdgeS000G033082F00AtanH1 q11EdgeS000G033082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cdbabd3b7504a05 : q11EdgeS000G033082F00AtanH0 = N3.frac (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanH0_exact : hsum (-q11EdgeS000G033082F00AtanDown ^ 2) 0 6 = q11EdgeS000G033082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge8 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (-7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F00AtanH0 = N3.frac (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6cdbabd3b7504a05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F00AtanH1 = N3.frac (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_896f1b852cd2b8a8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7744109175653137849 : Int) * (147012373862036609800595666430222744690731739119681930139955404281314335951351655437592174427 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-1138479873359547239783322234951940826944135390438615956603195889801539371808117744801825386763429174269483587523 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH1) = N3.frac (-1138479873359547239783322234951940826944135390438615956603195889801539371808117744801825386763429174269483587523) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-1138479873359547239783322234951940826944135390438615956603195889801539371808117744801825386763429174269483587523 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH1)) = N3.frac (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F00AtanDown ^ 2)) * q11EdgeS000G033082F00AtanH1)) = q11EdgeS000G033082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F00AtanDown ^ 2) 0 5 q11EdgeS000G033082F00AtanH1 q11EdgeS000G033082F00AtanH0 q11EdgeS000G033082F00AtanH1_exact hBridge33
theorem q11EdgeS000G033082F00AtanP0_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9fec756491aed0a8 : q11EdgeS000G033082F00AtanP1 = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanP1_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP1 = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9fec756491aed0a8
  have hBridge2 : q11EdgeS000G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge10 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7744109175653137849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00AtanP0 * (q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7744109175653137849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (7744109175653137849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F00AtanP0 * (q11EdgeS000G033082F00AtanDown ^ 2)) = q11EdgeS000G033082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00AtanDown ^ 2) 0 q11EdgeS000G033082F00AtanP0 q11EdgeS000G033082F00AtanP1 q11EdgeS000G033082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44cd22fb85477d15 : q11EdgeS000G033082F00AtanP2 = N3.frac (59971226924435122243387918199796346801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanP2_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP2 = N3.frac (59971226924435122243387918199796346801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_44cd22fb85477d15
  have hBridge2 : q11EdgeS000G033082F00AtanP1 = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9fec756491aed0a8
  have hBridge3 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge10 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7744109175653137849 : Int) * (7744109175653137849 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (59971226924435122243387918199796346801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00AtanP1 * (q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (59971226924435122243387918199796346801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59971226924435122243387918199796346801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (59971226924435122243387918199796346801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F00AtanP1 * (q11EdgeS000G033082F00AtanDown ^ 2)) = q11EdgeS000G033082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00AtanDown ^ 2) 1 q11EdgeS000G033082F00AtanP1 q11EdgeS000G033082F00AtanP2 q11EdgeS000G033082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9379b9f7245802b9 : q11EdgeS000G033082F00AtanP3 = N3.frac (464423728700694540012583401697290811758708937362663171049) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanP3_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP3 = N3.frac (464423728700694540012583401697290811758708937362663171049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9379b9f7245802b9
  have hBridge2 : q11EdgeS000G033082F00AtanP2 = N3.frac (59971226924435122243387918199796346801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_44cd22fb85477d15
  have hBridge3 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge10 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59971226924435122243387918199796346801 : Int) * (7744109175653137849 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (464423728700694540012583401697290811758708937362663171049 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00AtanP2 * (q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (464423728700694540012583401697290811758708937362663171049) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464423728700694540012583401697290811758708937362663171049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (464423728700694540012583401697290811758708937362663171049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F00AtanP2 * (q11EdgeS000G033082F00AtanDown ^ 2)) = q11EdgeS000G033082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00AtanDown ^ 2) 2 q11EdgeS000G033082F00AtanP2 q11EdgeS000G033082F00AtanP3 q11EdgeS000G033082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_286572d3de067138 : q11EdgeS000G033082F00AtanP4 = N3.frac (3596548058822092131371982933206563503901487237904247227721280831025462933601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanP4_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP4 = N3.frac (3596548058822092131371982933206563503901487237904247227721280831025462933601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_286572d3de067138
  have hBridge2 : q11EdgeS000G033082F00AtanP3 = N3.frac (464423728700694540012583401697290811758708937362663171049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9379b9f7245802b9
  have hBridge3 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge10 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464423728700694540012583401697290811758708937362663171049 : Int) * (7744109175653137849 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3596548058822092131371982933206563503901487237904247227721280831025462933601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00AtanP3 * (q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (3596548058822092131371982933206563503901487237904247227721280831025462933601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3596548058822092131371982933206563503901487237904247227721280831025462933601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3596548058822092131371982933206563503901487237904247227721280831025462933601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F00AtanP3 * (q11EdgeS000G033082F00AtanDown ^ 2)) = q11EdgeS000G033082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00AtanDown ^ 2) 3 q11EdgeS000G033082F00AtanP3 q11EdgeS000G033082F00AtanP4 q11EdgeS000G033082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f72578138ab26b3b : q11EdgeS000G033082F00AtanP5 = N3.frac (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanP5_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP5 = N3.frac (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f72578138ab26b3b
  have hBridge2 : q11EdgeS000G033082F00AtanP4 = N3.frac (3596548058822092131371982933206563503901487237904247227721280831025462933601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_286572d3de067138
  have hBridge3 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge10 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3596548058822092131371982933206563503901487237904247227721280831025462933601 : Int) * (7744109175653137849 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00AtanP4 * (q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F00AtanP4 * (q11EdgeS000G033082F00AtanDown ^ 2)) = q11EdgeS000G033082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00AtanDown ^ 2) 4 q11EdgeS000G033082F00AtanP4 q11EdgeS000G033082F00AtanP5 q11EdgeS000G033082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a054a5c4476a3c3 : q11EdgeS000G033082F00AtanP6 = N3.frac (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanP6_exact : (q11EdgeS000G033082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G033082F00AtanP6 = N3.frac (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7a054a5c4476a3c3
  have hBridge2 : q11EdgeS000G033082F00AtanP5 = N3.frac (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f72578138ab26b3b
  have hBridge3 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2782823957 : Int) * (2782823957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7744109175653137849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F00AtanDown ^ 2) = (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanDown) := pow_two q11EdgeS000G033082F00AtanDown
  have hBridge10 : (q11EdgeS000G033082F00AtanDown ^ 2) = N3.frac (7744109175653137849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27852060823001645030217265099352482952642901174819809210130416528574002696222823213856386964249 : Int) * (7744109175653137849 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F00AtanP5 * (q11EdgeS000G033082F00AtanDown ^ 2)) = N3.frac (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F00AtanP5 * (q11EdgeS000G033082F00AtanDown ^ 2)) = q11EdgeS000G033082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F00AtanDown ^ 2) 5 q11EdgeS000G033082F00AtanP5 q11EdgeS000G033082F00AtanP6 q11EdgeS000G033082F00AtanP5_exact hBridge19
def q11EdgeS000G033082F00AtanSeries : QI := ⟨((5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Rat) / (45045 * 2 ^ 481)), ((5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G033082F00AtanShifted : QI := ⟨((5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Rat) / (45045 * 2 ^ 481)), ((5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G033082F00AtanPositive : QI := ⟨((8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G033082F00AtanValue : QI := ⟨((1704849276103 : Rat) / 1099511627776), ((1704849276105 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47c306cf949fc5b1 : q11EdgeS000G033082F00AtanSeries.lo = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff43fb4fb0a9d797 : q11EdgeS000G033082F00AtanSeries.hi = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanSeries_exact : atser q11EdgeS000G033082F00AtanRatio = q11EdgeS000G033082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082F00AtanRatio q11EdgeS000G033082F00AtanDown q11EdgeS000G033082F00AtanUp q11EdgeS000G033082F00AtanH0 q11EdgeS000G033082F00AtanP6 q11EdgeS000G033082F00AtanSeries
    q11EdgeS000G033082F00AtanDown_exact q11EdgeS000G033082F00AtanUp_exact q11EdgeS000G033082F00AtanH0_exact q11EdgeS000G033082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00AtanDown = N3.frac (2782823957) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G033082F00AtanUp = N3.frac (22262591657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082F00AtanH0 = N3.frac (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6cdbabd3b7504a05
  have hBridge7 : q11EdgeS000G033082F00AtanP6 = N3.frac (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7a054a5c4476a3c3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2782823957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2782823957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2782823957 : Int) * (8331866370621444558628556152069102126226357657344105616492178337661921235178840977015356412722137492175520920856637 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (23186117342687996895698837124297632516342346093707574102312688181162029779902709850331620182216743797473939667514550406052609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanH0) = N3.frac (23186117342687996895698837124297632516342346093707574102312688181162029779902709850331620182216743797473939667514550406052609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2782823957 : Int) * (215689399780256325414751139057800494322246833495038716814361844735596553207240774253159408600796505461316231760401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) = N3.frac (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) / (13 : Rat)) = N3.frac (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((23186117342687996895698837124297632516342346093707574102312688181162029779902709850331620182216743797473939667514550406052609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanH0) - ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) / (13 : Rat))) = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((23186117342687996895698837124297632516342346093707574102312688181162029779902709850331620182216743797473939667514550406052609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (600225628979447837964957430963085623326390966317383781793544863196932418951734812458920785194248364679632146495808186726757 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5693653857163604815354074784334293372668588686533271326909773501199472223694412213672515530562750648791680170322129152967044643847859157099421521933 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanH0) + ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) / (13 : Rat))) = N3.frac (5693653857163604815354074784334293372668588686533271326909773501199472223694412213672515530562750648791680170322129152967044643847859157099421521933) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22262591657 : Int) * 137438953472 - (2782823957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G033082F00AtanUp - q11EdgeS000G033082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5693653857163604815354074784334293372668588686533271326909773501199472223694412213672515530562750648791680170322129152967044643847859157099421521933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanH0) + ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F00AtanUp - q11EdgeS000G033082F00AtanDown)) = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082F00AtanSeries.lo = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47c306cf949fc5b1
  have hBridge52 : q11EdgeS000G033082F00AtanSeries.hi = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff43fb4fb0a9d797
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanH0) - ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) / (13 : Rat))) = q11EdgeS000G033082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanH0) + ((q11EdgeS000G033082F00AtanDown * q11EdgeS000G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F00AtanUp - q11EdgeS000G033082F00AtanDown)) = q11EdgeS000G033082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a4c29e1d27d595e : q11EdgeS000G033082F00AtanShifted.lo = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9226a9af078826e1 : q11EdgeS000G033082F00AtanShifted.hi = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanShifted_exact : atanS q11EdgeS000G033082F00AtanReduced = q11EdgeS000G033082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082F00AtanReduced q11EdgeS000G033082F00AtanRatio q11EdgeS000G033082F00AtanIndex q11EdgeS000G033082F00AtanSeries q11EdgeS000G033082F00AtanShifted
    q11EdgeS000G033082F00AtanIndex_exact q11EdgeS000G033082F00AtanRatio_exact q11EdgeS000G033082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00AtanSeries.lo = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47c306cf949fc5b1
  have hBridge5 : q11EdgeS000G033082F00AtanSeries.hi = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff43fb4fb0a9d797
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082F00AtanSeries.lo) = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082F00AtanSeries.hi) = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082F00AtanShifted.lo = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a4c29e1d27d595e
  have hBridge17 : q11EdgeS000G033082F00AtanShifted.hi = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9226a9af078826e1
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082F00AtanSeries.lo) = q11EdgeS000G033082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082F00AtanSeries.hi) = q11EdgeS000G033082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c2c1ebca162f65e : q11EdgeS000G033082F00AtanPositive.lo = N3.frac (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c0eecb7c3cd8c1f : q11EdgeS000G033082F00AtanPositive.hi = N3.frac (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F00AtanPositive_exact : atanP q11EdgeS000G033082F00AtanMagnitude = q11EdgeS000G033082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082F00AtanMagnitude q11EdgeS000G033082F00AtanReduced q11EdgeS000G033082F00AtanShifted q11EdgeS000G033082F00AtanPositive
    q11EdgeS000G033082F00AtanReduced_exact q11EdgeS000G033082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00AtanMagnitude = N3.frac (3633288795521720148861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (3633288795521720148861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3559723020696720148860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082F00AtanShifted.lo = N3.frac (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a4c29e1d27d595e
  have hBridge24 : q11EdgeS000G033082F00AtanShifted.hi = N3.frac (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9226a9af078826e1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (5693653857419389583603259256090498770530425907236082069817275392022751333242005156899609354439534054099504231343102182543249799980797173742866421773 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F00AtanShifted.hi) = N3.frac (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (5693653857163604815349915220725465799151491531536697143540121611802892754086582947770560788899415126541339849280733011799814793072643206365405095923 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F00AtanShifted.lo) = N3.frac (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082F00AtanPositive.lo = N3.frac (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c2c1ebca162f65e
  have hBridge46 : q11EdgeS000G033082F00AtanPositive.hi = N3.frac (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8c0eecb7c3cd8c1f
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F00AtanShifted.hi) = q11EdgeS000G033082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F00AtanShifted.lo) = q11EdgeS000G033082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082F00AtanValue_exact : atanI q11EdgeS000G033082F00AtanArgument = q11EdgeS000G033082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082F00AtanArgument q11EdgeS000G033082F00AtanMagnitude q11EdgeS000G033082F00AtanPositive q11EdgeS000G033082F00AtanValue
    q11EdgeS000G033082F00AtanMagnitude_exact q11EdgeS000G033082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00AtanArgument = N3.frac (3633288795521720148861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (3633288795521720148861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633288795521720148861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F00AtanPositive.lo = N3.frac (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5c2c1ebca162f65e
  have hBridge10 : q11EdgeS000G033082F00AtanPositive.hi = N3.frac (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8c0eecb7c3cd8c1f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704849276103 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1152245080092243402643050346006290763644164601561556310968749640178248132672646253122217760892891247139599254542373189682347001007465154094922297393967892858404864 rfl
  have hInt13 : (8317460574872030424511522167078394310006496096366982768182696002840870179746861399558310116400333903028187610672325484739160194420582729997249326306614487018481639 : Int) * 1099511627776 < ((1704849276103 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4211950302940893730481646279361185747069244949537977742469464671281288228073216416186222959188247205042957054675604766262685273790872431797634502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G033082F00AtanPositive.lo) = N3.frac (1704849276103) 1099511627776 := root129_rdn_cert (1704849276103 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704849276105 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1152245109669451760593192087520390070317760781901606495288874607103203674298877528819404997419728558429729808726095487116992495866943576714039003411404597911093247 rfl
  have hInt17 : (8317460574876909131818565922988406968545405528737353951362582054277929483680194404730892690582681817745696999904719114369294377313034809401330973540477085592475673 : Int) * 1099511627776 ≤ (1704849276105 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4211950273363685372531504537847086440395648769197927558149339704356332686446985140489035722661409893752826500491882468828039778931394009178517796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G033082F00AtanPositive.hi) = N3.frac (1704849276105) 1099511627776 := root129_rup_cert (1704849276105 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082F00AtanValue.lo = N3.frac (1704849276103) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G033082F00AtanValue.hi = N3.frac (1704849276105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704849276103 : Int) * 1099511627776 = (1704849276103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082F00AtanPositive.lo) = q11EdgeS000G033082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704849276105 : Int) * 1099511627776 = (1704849276105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082F00AtanPositive.hi) = q11EdgeS000G033082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082F00 : EV := ⟨⟨((312779746613 : Rat) / 1099511627776), ((312779746617 : Rat) / 1099511627776)⟩, ⟨((1172672439317 : Rat) / 1099511627776), ((586336219659 : Rat) / 549755813888)⟩, ⟨((1704849276103 : Rat) / 1099511627776), ((1704849276105 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G033082F00AtU_exact : edge q11EdgeS000G033082F00U q11EdgeS000G033082Y = q11EdgeS000G033082F00 := by
  refine q11Edge082_exact q11EdgeS000G033082F00U q11EdgeS000G033082Y q11EdgeS000G033082F00LogArgument q11EdgeS000G033082F00AtanArgument q11EdgeS000G033082F00LogValue q11EdgeS000G033082F00AtanValue q11EdgeS000G033082F00
    q11EdgeS000G033082F00LogArgument_exact q11EdgeS000G033082F00AtanArgument_exact q11EdgeS000G033082F00LogValue_exact q11EdgeS000G033082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F00U = N3.frac (3633288795521720148861) (1250825601834534445000) := rfl
  have hBridge5 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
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
  have hInt17 : 0 < (1250825601834534445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250825601834534444999 rfl
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (3633288795521720148861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633288795521720148861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082F00LogValue.lo = N3.frac (1172672439317) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082F00LogValue.hi = N3.frac (586336219659) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172672439317 : Int) * (1099511627776 : Int) = (1172672439317 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) = N3.frac (1172672439317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (586336219659 : Int) * (549755813888 : Int) = (586336219659 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) = N3.frac (586336219659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082F00AtanValue.lo = N3.frac (1704849276103) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G033082F00AtanValue.hi = N3.frac (1704849276105) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172672439317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73160811541 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) - (1 : Rat)) = N3.frac (73160811541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633288795521720148861 : Int) * (73160811541 : Int) * (1375297293536983819433090744320000 : Int) = (265814356843191452582962086804801 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) - (1 : Rat))) = N3.frac (265814356843191452582962086804801) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (1704849276103 : Int) * (4297804042303074435728408576 : Int) = (391932993613617348459296875 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.lo) = N3.frac (391932993613617348459296875) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((265814356843191452582962086804801 : Int) * 4297804042303074435728408576 + (391932993613617348459296875 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (391232914799549004089937086804801 : Int) * 1375297293536983819433090744320000 * 4297804042303074435728408576 := rfl
  have hBridge57 : ((q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.lo)) = N3.frac (391232914799549004089937086804801) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((586336219659 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36580405771 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) - (1 : Rat)) = N3.frac (36580405771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633288795521720148861 : Int) * (36580405771 : Int) * (687648646768491909716545372160000 : Int) = (132907178423412370689241903476831 : Int) * 1250825601834534445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) - (1 : Rat))) = N3.frac (132907178423412370689241903476831) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (1704849276105 : Int) * (4297804042303074435728408576 : Int) = (391932993614077134551953125 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.hi) = N3.frac (391932993614077134551953125) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((132907178423412370689241903476831 : Int) * 4297804042303074435728408576 + (391932993614077134551953125 : Int) * 687648646768491909716545372160000) * (687648646768491909716545372160000 : Int) = (195616457401664712217554403476831 : Int) * 687648646768491909716545372160000 * 4297804042303074435728408576 := rfl
  have hBridge77 : ((q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.hi)) = N3.frac (195616457401664712217554403476831) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (312779746613 : Int) * 1375297293536983819433090744320000 ≤ (391232914799549004089937086804801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 758764651043339498332989293592576 rfl
  have hInt80 : (391232914799549004089937086804801 : Int) * 1099511627776 < ((312779746613 : Int)+1) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616532642493644321100101450727423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.lo))) = N3.frac (312779746613) 1099511627776 := root129_rdn_cert (312779746613 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687648646768491909716545372160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((312779746617 : Int)-1) * 687648646768491909716545372160000 < (195616457401664712217554403476831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394744448914826921574906101497855 rfl
  have hInt84 : (195616457401664712217554403476831 : Int) * 1099511627776 ≤ (312779746617 : Int) * 687648646768491909716545372160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292904197853664988141639270662144 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.hi))) = N3.frac (312779746617) 1099511627776 := root129_rup_cert (312779746617 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082F00.g.lo = N3.frac (312779746613) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (312779746613 : Int) * 1099511627776 = (312779746613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.lo))) = q11EdgeS000G033082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082F00.g.hi = N3.frac (312779746617) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (312779746617 : Int) * 1099511627776 = (312779746617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F00AtanValue.hi))) = q11EdgeS000G033082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082F00.l.lo = N3.frac (1172672439317) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172672439317 : Int) * 1099511627776 = (1172672439317 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.lo) = q11EdgeS000G033082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082F00.l.hi = N3.frac (586336219659) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (586336219659 : Int) * 549755813888 = (586336219659 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F00LogValue.hi) = q11EdgeS000G033082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082F00.a.lo = N3.frac (1704849276103) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704849276103 : Int) * 1099511627776 = (1704849276103 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G033082F00AtanValue.lo = q11EdgeS000G033082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082F00.a.hi = N3.frac (1704849276105) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704849276105 : Int) * 1099511627776 = (1704849276105 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G033082F00AtanValue.hi = q11EdgeS000G033082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082F00_exact : edge (q11EdgeS000G033082X + frequencyEdge 0) q11EdgeS000G033082Y = q11EdgeS000G033082F00 := by
  rw [q11EdgeS000G033082F00U_exact]
  exact q11EdgeS000G033082F00AtU_exact

end Li2Lean.P0.Q11Data
end
