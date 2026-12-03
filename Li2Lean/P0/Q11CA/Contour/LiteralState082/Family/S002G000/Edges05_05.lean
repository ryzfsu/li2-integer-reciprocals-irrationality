/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G000.Coordinates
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
def q11EdgeS002G000082P05U : Rat := ((59667258404543258653 : Rat) / 39211791938603922500)
def q11EdgeS002G000082P05LogArgument : Rat := ((3590763829234570557255455694588059374409 : Rat) / 1537564627036363562677718332386006250000)
def q11EdgeS002G000082P05AtanArgument : Rat := ((59667258404543258653 : Rat) / 5530108834375000000)
theorem q11EdgeS002G000082P05U_exact : q11EdgeS002G000082X - pinnedEdge 5 = q11EdgeS002G000082P05U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (28 : Int) * 78423583877207845000) * (39211791938603922500 : Int) = (59667258404543258653 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 5) = N3.frac (59667258404543258653) (39211791938603922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P05U = N3.frac (59667258404543258653) (39211791938603922500) := rfl
  have hInt9 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59667258404543258653 : Int) * 39211791938603922500 = (59667258404543258653 : Int) * 39211791938603922500 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 5) = q11EdgeS002G000082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P05LogArgument_exact : q11EdgeS002G000082P05U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P05LogArgument := by
  have hBridge1 : q11EdgeS002G000082P05U = N3.frac (59667258404543258653) (39211791938603922500) := rfl
  have hInt2 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59667258404543258653 : Int) * (59667258404543258653 : Int) * (1537564627036363562677718332386006250000 : Int) = (3560181725514538136073815069588059374409 : Int) * 39211791938603922500 * 39211791938603922500 := rfl
  have hBridge6 : (q11EdgeS002G000082P05U * q11EdgeS002G000082P05U) = N3.frac (3560181725514538136073815069588059374409) (1537564627036363562677718332386006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05U ^ 2) = (q11EdgeS002G000082P05U * q11EdgeS002G000082P05U) := pow_two q11EdgeS002G000082P05U
  have hBridge8 : (q11EdgeS002G000082P05U ^ 2) = N3.frac (3560181725514538136073815069588059374409) (1537564627036363562677718332386006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3560181725514538136073815069588059374409 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 1537564627036363562677718332386006250000) * (1537564627036363562677718332386006250000 : Int) = (3590763829234570557255455694588059374409 : Int) * 1537564627036363562677718332386006250000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P05U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (3590763829234570557255455694588059374409) (1537564627036363562677718332386006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P05LogArgument = N3.frac (3590763829234570557255455694588059374409) (1537564627036363562677718332386006250000) := rfl
  have hInt23 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3590763829234570557255455694588059374409 : Int) * 1537564627036363562677718332386006250000 = (3590763829234570557255455694588059374409 : Int) * 1537564627036363562677718332386006250000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P05U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P05AtanArgument_exact : q11EdgeS002G000082P05U / q11EdgeS002G000082Y = q11EdgeS002G000082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P05U = N3.frac (59667258404543258653) (39211791938603922500) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59667258404543258653 : Int) * 15684716775441569 * (5530108834375000000 : Int) = (59667258404543258653 : Int) * 39211791938603922500 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P05U / q11EdgeS002G000082Y) = N3.frac (59667258404543258653) (5530108834375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P05AtanArgument = N3.frac (59667258404543258653) (5530108834375000000) := rfl
  have hInt10 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59667258404543258653 : Int) * 5530108834375000000 = (59667258404543258653 : Int) * 5530108834375000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P05U / q11EdgeS002G000082Y) = q11EdgeS002G000082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P05LogK : Int := 1
def q11EdgeS002G000082P05LogDown : Rat := ((641938314887 : Rat) / 549755813888)
def q11EdgeS002G000082P05LogUp : Rat := ((1283876629775 : Rat) / 1099511627776)
def q11EdgeS002G000082P05LogY : Rat := ((92182500999 : Rat) / 1191694128775)
theorem q11EdgeS002G000082P05LogK_exact : logRed q11EdgeS002G000082P05LogArgument = q11EdgeS002G000082P05LogK := by
  have hBridge1 : q11EdgeS002G000082P05LogArgument = N3.frac (3590763829234570557255455694588059374409) (1537564627036363562677718332386006250000) := rfl
  have hInt2 : (1537564627036363562677718332386006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-647654065941297720003624359088067803511 : Int) * 3590763829234570557255455694588059374409 + (1512504094427058660492839236986462933663 : Int) * 1537564627036363562677718332386006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P05LogArgument.num = (3590763829234570557255455694588059374409 : Int) ∧ q11EdgeS002G000082P05LogArgument.den = (1537564627036363562677718332386006250000 : Nat) := N3.canonical hInt2 (-647654065941297720003624359088067803511) (1512504094427058660492839236986462933663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3590763829234570557255455694588059374409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3590763829234570557255455694588059374409 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3590763829234570557255455694588059374409 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1537564627036363562677718332386006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1537564627036363562677718332386006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1537564627036363562677718332386006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3075129254072727125355436664772012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3590763829234570557255455694588059374409 : Int) * 1 * (3075129254072727125355436664772012500000 : Int) = (3590763829234570557255455694588059374409 : Int) * 1537564627036363562677718332386006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P05LogArgument / pow2z (1 : Int)) = N3.frac (3590763829234570557255455694588059374409) (3075129254072727125355436664772012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3075129254072727125355436664772012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3075129254072727125355436664772012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3590763829234570557255455694588059374409 : Int) * 3 ≤ (4 : Int) * 3075129254072727125355436664772012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528225528587196829655379575323871876773 rfl
  have hBridge42 : (q11EdgeS002G000082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3075129254072727125355436664772012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3075129254072727125355436664772012499999 rfl
  have hInt45 : (2 : Int) * 3075129254072727125355436664772012500000 ≤ (3590763829234570557255455694588059374409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4622032979558257421055493754220153123227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3590763829234570557255455694588059374409 : Int) - (Nat.log2 1537564627036363562677718332386006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G000082P05LogDown_exact : rdn (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK) = q11EdgeS002G000082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogArgument = N3.frac (3590763829234570557255455694588059374409) (1537564627036363562677718332386006250000) := rfl
  have hInt10 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3075129254072727125355436664772012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3590763829234570557255455694588059374409 : Int) * 1 * (3075129254072727125355436664772012500000 : Int) = (3590763829234570557255455694588059374409 : Int) * 1537564627036363562677718332386006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK) = N3.frac (3590763829234570557255455694588059374409) (3075129254072727125355436664772012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3075129254072727125355436664772012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283876629774 : Int) * 3075129254072727125355436664772012500000 ≤ (3590763829234570557255455694588059374409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2558104349780250797563435949975652984384 rfl
  have hInt18 : (3590763829234570557255455694588059374409 : Int) * 1099511627776 < ((1283876629774 : Int)+1) * 3075129254072727125355436664772012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517024904292476327792000714796359515615 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK)) = N3.frac (1283876629774) 1099511627776 := root129_rdn_cert (1283876629774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P05LogDown = N3.frac (641938314887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283876629774 : Int) * 549755813888 = (641938314887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK)) = q11EdgeS002G000082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P05LogUp_exact : rup (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK) = q11EdgeS002G000082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogArgument = N3.frac (3590763829234570557255455694588059374409) (1537564627036363562677718332386006250000) := rfl
  have hInt10 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3075129254072727125355436664772012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3590763829234570557255455694588059374409 : Int) * 1 * (3075129254072727125355436664772012500000 : Int) = (3590763829234570557255455694588059374409 : Int) * 1537564627036363562677718332386006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK) = N3.frac (3590763829234570557255455694588059374409) (3075129254072727125355436664772012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3075129254072727125355436664772012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283876629775 : Int)-1) * 3075129254072727125355436664772012500000 < (3590763829234570557255455694588059374409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558104349780250797563435949975652984383 rfl
  have hInt18 : (3590763829234570557255455694588059374409 : Int) * 1099511627776 ≤ (1283876629775 : Int) * 3075129254072727125355436664772012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517024904292476327792000714796359515616 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK)) = N3.frac (1283876629775) 1099511627776 := root129_rup_cert (1283876629775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P05LogUp = N3.frac (1283876629775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283876629775 : Int) * 1099511627776 = (1283876629775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P05LogArgument / pow2z q11EdgeS002G000082P05LogK)) = q11EdgeS002G000082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P05LogY_exact : logCoordinate q11EdgeS002G000082P05LogDown = q11EdgeS002G000082P05LogY := by
  have hBridge1 : q11EdgeS002G000082P05LogDown = N3.frac (641938314887) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((641938314887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (92182500999 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P05LogDown - (1 : Rat)) = N3.frac (92182500999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((641938314887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1191694128775 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P05LogDown + (1 : Rat)) = N3.frac (1191694128775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92182500999 : Int) * 549755813888 * (1191694128775 : Int) = (92182500999 : Int) * 549755813888 * (1191694128775 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P05LogDown - (1 : Rat)) / (q11EdgeS002G000082P05LogDown + (1 : Rat))) = N3.frac (92182500999) (1191694128775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P05LogDown = ((q11EdgeS002G000082P05LogDown - (1 : Rat)) / (q11EdgeS002G000082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P05LogDown = N3.frac (92182500999) (1191694128775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt23 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92182500999 : Int) * 1191694128775 = (92182500999 : Int) * 1191694128775 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P05LogDown = q11EdgeS002G000082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P05LogH0 : Rat := ((445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132 : Rat) / 444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125)
def q11EdgeS002G000082P05LogH1 : Rat := ((314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021 : Rat) / 939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375)
def q11EdgeS002G000082P05LogH2 : Rat := ((44296600965445825106094907251502951615969060979155301824239692564329553632 : Rat) / 220536015220555843531483934121783393913202186339033887252416317596923828125)
def q11EdgeS002G000082P05LogH3 : Rat := ((22288366203986788645297024032212871874152096802007 : Rat) / 155292300580217637907263388688490851457738780078125)
def q11EdgeS002G000082P05LogH4 : Rat := ((15697962383538744836988884 : Rat) / 140593354759123822017061875)
def q11EdgeS002G000082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P05LogP1 : Rat := ((8497613490430635998001 : Rat) / 1420134896556806283000625)
def q11EdgeS002G000082P05LogP2 : Rat := ((72209435032748736631971268629754317275996001 : Rat) / 2016783124418410881912511541408972096853750390625)
def q11EdgeS002G000082P05LogP3 : Rat := ((613607869270660238304712341918394956580575985467240423651919994001 : Rat) / 2864104093773452513395895248334849271600028394013427107174237890869140625)
def q11EdgeS002G000082P05LogP4 : Rat := ((5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001 : Rat) / 4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625)
def q11EdgeS002G000082P05LogP5 : Rat := ((44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001 : Rat) / 5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625)
def q11EdgeS002G000082P05LogP6 : Rat := ((376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001 : Rat) / 8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625)
theorem q11EdgeS002G000082P05LogH6_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 6 0 = q11EdgeS002G000082P05LogH6 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P05LogH5_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 5 1 = q11EdgeS002G000082P05LogH5 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8497613490430635998001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1420134896556806283000625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH6)) = q11EdgeS002G000082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 5 0 q11EdgeS002G000082P05LogH6 q11EdgeS002G000082P05LogH5 q11EdgeS002G000082P05LogH6_exact hBridge32
theorem q11EdgeS002G000082P05LogH4_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 4 2 = q11EdgeS002G000082P05LogH4 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH4 = N3.frac (15697962383538744836988884) (140593354759123822017061875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15621483862124869113006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8497613490430635998001 : Int) * (1 : Int) * (15621483862124869113006875 : Int) = (8497613490430635998001 : Int) * 1420134896556806283000625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH5) = N3.frac (8497613490430635998001) (15621483862124869113006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15621483862124869113006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140593354759123822017061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15621483862124869113006875 + (8497613490430635998001 : Int) * 9) * (140593354759123822017061875 : Int) = (15697962383538744836988884 : Int) * 9 * 15621483862124869113006875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH5)) = N3.frac (15697962383538744836988884) (140593354759123822017061875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140593354759123822017061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140593354759123822017061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15697962383538744836988884 : Int) * 140593354759123822017061875 = (15697962383538744836988884 : Int) * 140593354759123822017061875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH5)) = q11EdgeS002G000082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 4 1 q11EdgeS002G000082P05LogH5 q11EdgeS002G000082P05LogH4 q11EdgeS002G000082P05LogH5_exact hBridge32
theorem q11EdgeS002G000082P05LogH3_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 3 3 = q11EdgeS002G000082P05LogH3 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH3 = N3.frac (22288366203986788645297024032212871874152096802007) (155292300580217637907263388688490851457738780078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P05LogH4 = N3.frac (15697962383538744836988884) (140593354759123822017061875) := rfl
  have hInt19 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140593354759123822017061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22184614368602519701037626955498693065391254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8497613490430635998001 : Int) * (15697962383538744836988884 : Int) * (22184614368602519701037626955498693065391254296875 : Int) = (14821690769181277751342439530596972680120357876 : Int) * 1420134896556806283000625 * 140593354759123822017061875 := rfl
  have hBridge23 : ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH4) = N3.frac (14821690769181277751342439530596972680120357876) (22184614368602519701037626955498693065391254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22184614368602519701037626955498693065391254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155292300580217637907263388688490851457738780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22184614368602519701037626955498693065391254296875 + (14821690769181277751342439530596972680120357876 : Int) * 7) * (155292300580217637907263388688490851457738780078125 : Int) = (22288366203986788645297024032212871874152096802007 : Int) * 7 * 22184614368602519701037626955498693065391254296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH4)) = N3.frac (22288366203986788645297024032212871874152096802007) (155292300580217637907263388688490851457738780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155292300580217637907263388688490851457738780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155292300580217637907263388688490851457738780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22288366203986788645297024032212871874152096802007 : Int) * 155292300580217637907263388688490851457738780078125 = (22288366203986788645297024032212871874152096802007 : Int) * 155292300580217637907263388688490851457738780078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH4)) = q11EdgeS002G000082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 3 2 q11EdgeS002G000082P05LogH4 q11EdgeS002G000082P05LogH3 q11EdgeS002G000082P05LogH4_exact hBridge32
theorem q11EdgeS002G000082P05LogH2_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 2 4 = q11EdgeS002G000082P05LogH2 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH2 = N3.frac (44296600965445825106094907251502951615969060979155301824239692564329553632) (220536015220555843531483934121783393913202186339033887252416317596923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P05LogH3 = N3.frac (22288366203986788645297024032212871874152096802007) (155292300580217637907263388688490851457738780078125) := rfl
  have hInt19 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155292300580217637907263388688490851457738780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8497613490430635998001 : Int) * (22288366203986788645297024032212871874152096802007 : Int) * (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) = (189397921334656399798120427146272833328623711348524373756429044944788007 : Int) * 1420134896556806283000625 * 155292300580217637907263388688490851457738780078125 := rfl
  have hBridge23 : ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH3) = N3.frac (189397921334656399798120427146272833328623711348524373756429044944788007) (220536015220555843531483934121783393913202186339033887252416317596923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 220536015220555843531483934121783393913202186339033887252416317596923828125 + (189397921334656399798120427146272833328623711348524373756429044944788007 : Int) * 5) * (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) = (44296600965445825106094907251502951615969060979155301824239692564329553632 : Int) * 5 * 220536015220555843531483934121783393913202186339033887252416317596923828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH3)) = N3.frac (44296600965445825106094907251502951615969060979155301824239692564329553632) (220536015220555843531483934121783393913202186339033887252416317596923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44296600965445825106094907251502951615969060979155301824239692564329553632 : Int) * 220536015220555843531483934121783393913202186339033887252416317596923828125 = (44296600965445825106094907251502951615969060979155301824239692564329553632 : Int) * 220536015220555843531483934121783393913202186339033887252416317596923828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH3)) = q11EdgeS002G000082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 2 3 q11EdgeS002G000082P05LogH3 q11EdgeS002G000082P05LogH2 q11EdgeS002G000082P05LogH3_exact hBridge32
theorem q11EdgeS002G000082P05LogH1_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 1 5 = q11EdgeS002G000082P05LogH1 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH1 = N3.frac (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021) (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P05LogH2 = N3.frac (44296600965445825106094907251502951615969060979155301824239692564329553632) (220536015220555843531483934121783393913202186339033887252416317596923828125) := rfl
  have hInt19 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (220536015220555843531483934121783393913202186339033887252416317596923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313190891162294328818503168949917721684226678278317558837792560877731299323442159170910186767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8497613490430635998001 : Int) * (44296600965445825106094907251502951615969060979155301824239692564329553632 : Int) * (313190891162294328818503168949917721684226678278317558837792560877731299323442159170910186767578125 : Int) = (376415393944195178250539588091132386518750497475442753850178190187151343649439171901775174289632 : Int) * 1420134896556806283000625 * 220536015220555843531483934121783393913202186339033887252416317596923828125 := rfl
  have hBridge23 : ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH2) = N3.frac (376415393944195178250539588091132386518750497475442753850178190187151343649439171901775174289632) (313190891162294328818503168949917721684226678278317558837792560877731299323442159170910186767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313190891162294328818503168949917721684226678278317558837792560877731299323442159170910186767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313190891162294328818503168949917721684226678278317558837792560877731299323442159170910186767578125 + (376415393944195178250539588091132386518750497475442753850178190187151343649439171901775174289632 : Int) * 3) * (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 : Int) = (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021 : Int) * 3 * 313190891162294328818503168949917721684226678278317558837792560877731299323442159170910186767578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH2)) = N3.frac (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021) (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021 : Int) * 939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 = (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021 : Int) * 939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH2)) = q11EdgeS002G000082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 1 4 q11EdgeS002G000082P05LogH2 q11EdgeS002G000082P05LogH1 q11EdgeS002G000082P05LogH2_exact hBridge32
theorem q11EdgeS002G000082P05LogH0_exact : hsum (q11EdgeS002G000082P05LogY ^ 2) 0 6 = q11EdgeS002G000082P05LogH0 := by
  have hBridge1 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt2 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge6 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge8 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P05LogH0 = N3.frac (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132) (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P05LogH1 = N3.frac (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021) (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375) := rfl
  have hInt19 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8497613490430635998001 : Int) * (314320137344126914353254787714191118843782929770743887099343095448292753354390476686615512290447021 : Int) * (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) = (890323679803154401905763997608571747631685037555113040508815615324321927104465138584032854348518066211359274755584135007 : Int) * 1420134896556806283000625 * 939572673486882986455509506849753165052680034834952676513377682633193897970326477512730560302734375 := rfl
  have hBridge23 : ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH1) = N3.frac (890323679803154401905763997608571747631685037555113040508815615324321927104465138584032854348518066211359274755584135007) (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 + (890323679803154401905763997608571747631685037555113040508815615324321927104465138584032854348518066211359274755584135007 : Int) * 1) * (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) = (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132 : Int) * 1 * 444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH1)) = N3.frac (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132) (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132 : Int) * 444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 = (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132 : Int) * 444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P05LogY ^ 2) * q11EdgeS002G000082P05LogH1)) = q11EdgeS002G000082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 0 5 q11EdgeS002G000082P05LogH1 q11EdgeS002G000082P05LogH0 q11EdgeS002G000082P05LogH1_exact hBridge32
theorem q11EdgeS002G000082P05LogP0_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P05LogP0 := by
  have hBridge1 : q11EdgeS002G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P05LogP1_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P05LogP1 := by
  have hBridge1 : q11EdgeS002G000082P05LogP1 = N3.frac (8497613490430635998001) (1420134896556806283000625) := rfl
  have hBridge2 : q11EdgeS002G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt4 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge8 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge10 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8497613490430635998001 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1 * 1420134896556806283000625 := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogP0 * (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8497613490430635998001 : Int) * 1420134896556806283000625 = (8497613490430635998001 : Int) * 1420134896556806283000625 := rfl
  have hBridge19 : (q11EdgeS002G000082P05LogP0 * (q11EdgeS002G000082P05LogY ^ 2)) = q11EdgeS002G000082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 0 q11EdgeS002G000082P05LogP0 q11EdgeS002G000082P05LogP1 q11EdgeS002G000082P05LogP0_exact hBridge19
theorem q11EdgeS002G000082P05LogP2_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P05LogP2 := by
  have hBridge1 : q11EdgeS002G000082P05LogP2 = N3.frac (72209435032748736631971268629754317275996001) (2016783124418410881912511541408972096853750390625) := rfl
  have hBridge2 : q11EdgeS002G000082P05LogP1 = N3.frac (8497613490430635998001) (1420134896556806283000625) := rfl
  have hBridge3 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt4 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge8 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge10 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge9.trans hBridge8
  have hInt11 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2016783124418410881912511541408972096853750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8497613490430635998001 : Int) * (8497613490430635998001 : Int) * (2016783124418410881912511541408972096853750390625 : Int) = (72209435032748736631971268629754317275996001 : Int) * 1420134896556806283000625 * 1420134896556806283000625 := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogP1 * (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (72209435032748736631971268629754317275996001) (2016783124418410881912511541408972096853750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2016783124418410881912511541408972096853750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2016783124418410881912511541408972096853750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72209435032748736631971268629754317275996001 : Int) * 2016783124418410881912511541408972096853750390625 = (72209435032748736631971268629754317275996001 : Int) * 2016783124418410881912511541408972096853750390625 := rfl
  have hBridge19 : (q11EdgeS002G000082P05LogP1 * (q11EdgeS002G000082P05LogY ^ 2)) = q11EdgeS002G000082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 1 q11EdgeS002G000082P05LogP1 q11EdgeS002G000082P05LogP2 q11EdgeS002G000082P05LogP1_exact hBridge19
theorem q11EdgeS002G000082P05LogP3_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P05LogP3 := by
  have hBridge1 : q11EdgeS002G000082P05LogP3 = N3.frac (613607869270660238304712341918394956580575985467240423651919994001) (2864104093773452513395895248334849271600028394013427107174237890869140625) := rfl
  have hBridge2 : q11EdgeS002G000082P05LogP2 = N3.frac (72209435032748736631971268629754317275996001) (2016783124418410881912511541408972096853750390625) := rfl
  have hBridge3 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt4 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge8 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge10 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge9.trans hBridge8
  have hInt11 : (2016783124418410881912511541408972096853750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2864104093773452513395895248334849271600028394013427107174237890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72209435032748736631971268629754317275996001 : Int) * (8497613490430635998001 : Int) * (2864104093773452513395895248334849271600028394013427107174237890869140625 : Int) = (613607869270660238304712341918394956580575985467240423651919994001 : Int) * 2016783124418410881912511541408972096853750390625 * 1420134896556806283000625 := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogP2 * (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (613607869270660238304712341918394956580575985467240423651919994001) (2864104093773452513395895248334849271600028394013427107174237890869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2864104093773452513395895248334849271600028394013427107174237890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2864104093773452513395895248334849271600028394013427107174237890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (613607869270660238304712341918394956580575985467240423651919994001 : Int) * 2864104093773452513395895248334849271600028394013427107174237890869140625 = (613607869270660238304712341918394956580575985467240423651919994001 : Int) * 2864104093773452513395895248334849271600028394013427107174237890869140625 := rfl
  have hBridge19 : (q11EdgeS002G000082P05LogP2 * (q11EdgeS002G000082P05LogY ^ 2)) = q11EdgeS002G000082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 2 q11EdgeS002G000082P05LogP2 q11EdgeS002G000082P05LogP3 q11EdgeS002G000082P05LogP2_exact hBridge19
theorem q11EdgeS002G000082P05LogP4_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P05LogP4 := by
  have hBridge1 : q11EdgeS002G000082P05LogP4 = N3.frac (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001) (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625) := rfl
  have hBridge2 : q11EdgeS002G000082P05LogP3 = N3.frac (613607869270660238304712341918394956580575985467240423651919994001) (2864104093773452513395895248334849271600028394013427107174237890869140625) := rfl
  have hBridge3 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt4 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge8 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge10 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge9.trans hBridge8
  have hInt11 : (2864104093773452513395895248334849271600028394013427107174237890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613607869270660238304712341918394956580575985467240423651919994001 : Int) * (8497613490430635998001 : Int) * (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 : Int) = (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001 : Int) * 2864104093773452513395895248334849271600028394013427107174237890869140625 * 1420134896556806283000625 := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogP3 * (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001) (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001 : Int) * 4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 = (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001 : Int) * 4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 := rfl
  have hBridge19 : (q11EdgeS002G000082P05LogP3 * (q11EdgeS002G000082P05LogY ^ 2)) = q11EdgeS002G000082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 3 q11EdgeS002G000082P05LogP3 q11EdgeS002G000082P05LogP4 q11EdgeS002G000082P05LogP3_exact hBridge19
theorem q11EdgeS002G000082P05LogP5_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P05LogP5 := by
  have hBridge1 : q11EdgeS002G000082P05LogP5 = N3.frac (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001) (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625) := rfl
  have hBridge2 : q11EdgeS002G000082P05LogP4 = N3.frac (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001) (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625) := rfl
  have hBridge3 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt4 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge8 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge10 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge9.trans hBridge8
  have hInt11 : (4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5214202507748760539389376238965783749890316725103627578970969557554371285146426567992001 : Int) * (8497613490430635998001 : Int) * (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 : Int) = (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001 : Int) * 4067414170938887387253287908440489892002943873744383881010292998412094796408339729492340087890625 * 1420134896556806283000625 := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogP4 * (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001) (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001 : Int) * 5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 = (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001 : Int) * 5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 := rfl
  have hBridge19 : (q11EdgeS002G000082P05LogP4 * (q11EdgeS002G000082P05LogY ^ 2)) = q11EdgeS002G000082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 4 q11EdgeS002G000082P05LogP4 q11EdgeS002G000082P05LogP5 q11EdgeS002G000082P05LogP4_exact hBridge19
theorem q11EdgeS002G000082P05LogP6_exact : (q11EdgeS002G000082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P05LogP6 := by
  have hBridge1 : q11EdgeS002G000082P05LogP6 = N3.frac (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001) (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625) := rfl
  have hBridge2 : q11EdgeS002G000082P05LogP5 = N3.frac (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001) (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625) := rfl
  have hBridge3 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hInt4 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge8 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge10 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge9.trans hBridge8
  have hInt11 : (5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44308277571683120390998544321571818749294647572838372080200733863268947757152927116662358262219586633219990001 : Int) * (8497613490430635998001 : Int) * (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 : Int) = (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001 : Int) * 5776276802899984827997210389620114259413278738241823643022362343061034177951893554231049477740794167391204929351806640625 * 1420134896556806283000625 := rfl
  have hBridge15 : (q11EdgeS002G000082P05LogP5 * (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001) (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001 : Int) * 8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 = (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001 : Int) * 8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 := rfl
  have hBridge19 : (q11EdgeS002G000082P05LogP5 * (q11EdgeS002G000082P05LogY ^ 2)) = q11EdgeS002G000082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05LogY ^ 2) 5 q11EdgeS002G000082P05LogP5 q11EdgeS002G000082P05LogP6 q11EdgeS002G000082P05LogP5_exact hBridge19
def q11EdgeS002G000082P05LogPositive : QI := ⟨((932567490891 : Rat) / 1099511627776), ((932567490893 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P05LogPositive_exact : logPos q11EdgeS002G000082P05LogArgument q11EdgeS002G000082P05LogK = q11EdgeS002G000082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P05LogArgument q11EdgeS002G000082P05LogK q11EdgeS002G000082P05LogDown q11EdgeS002G000082P05LogUp q11EdgeS002G000082P05LogY q11EdgeS002G000082P05LogH0 q11EdgeS002G000082P05LogP6 q11EdgeS002G000082P05LogPositive
    q11EdgeS002G000082P05LogDown_exact q11EdgeS002G000082P05LogUp_exact q11EdgeS002G000082P05LogY_exact q11EdgeS002G000082P05LogH0_exact q11EdgeS002G000082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05LogDown = N3.frac (641938314887) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082P05LogUp = N3.frac (1283876629775) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P05LogY = N3.frac (92182500999) (1191694128775) := rfl
  have hBridge7 : q11EdgeS002G000082P05LogH0 = N3.frac (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132) (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125) := rfl
  have hBridge8 : q11EdgeS002G000082P05LogP6 = N3.frac (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001) (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (641938314887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641938314886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1191694128775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191694128774 rfl
  have hInt15 : (0 : Int) * 1191694128775 ≤ (92182500999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92182500999 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G000082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92182500999 : Int) * (445663637503101986157690963998357369722454147882175533553230716031023953629400268814374842640389668955334138834844695463132 : Int) * (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) = (41082388709347672704580231460311851268799141839880339856064048500207350920435119955751977477258188456224368539521875835540016357668868 : Int) * 1191694128775 * 444773313823298831755785200000748797974822462844620420512721900415699631702295803675790809786041150889122779560089111328125 := rfl
  have hBridge21 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0) = N3.frac (41082388709347672704580231460311851268799141839880339856064048500207350920435119955751977477258188456224368539521875835540016357668868) (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41082388709347672704580231460311851268799141839880339856064048500207350920435119955751977477258188456224368539521875835540016357668868 : Int) * (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) = (82164777418695345409160462920623702537598283679760679712128097000414701840870239911503954954516376912448737079043751671080032715337736 : Int) * 1 * 530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) = N3.frac (82164777418695345409160462920623702537598283679760679712128097000414701840870239911503954954516376912448737079043751671080032715337736) (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9775576884005715808250212454900589458819457889828994485016839102869152940313198268780060315014433375872735716899450375652675327449299696014821529388427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92182500999 : Int) * (376514617230879665171630390164255076478699436839846292350689942685439443398909377053211540699512426723075008913369083424263875988001 : Int) * (9775576884005715808250212454900589458819457889828994485016839102869152940313198268780060315014433375872735716899450375652675327449299696014821529388427734375 : Int) = (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * 1191694128775 * 8203092259969849668314870610788613985230849481264781508629396748761499695854032104866749359146546556226852647396479890954370307981967926025390625 := rfl
  have hBridge31 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) = N3.frac (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999) (9775576884005715808250212454900589458819457889828994485016839102869152940313198268780060315014433375872735716899450375652675327449299696014821529388427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1191694128775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92182500999 : Int) * (92182500999 : Int) * (1420134896556806283000625 : Int) = (8497613490430635998001 : Int) * 1191694128775 * 1191694128775 := rfl
  have hBridge36 : (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) = N3.frac (8497613490430635998001) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G000082P05LogY ^ 2) = (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogY) := pow_two q11EdgeS002G000082P05LogY
  have hBridge38 : (q11EdgeS002G000082P05LogY ^ 2) = N3.frac (8497613490430635998001) (1420134896556806283000625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1420134896556806283000625 - (8497613490430635998001 : Int) * 1) * (1420134896556806283000625 : Int) = (1411637283066375647002624 : Int) * 1 * 1420134896556806283000625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2)) = N3.frac (1411637283066375647002624) (1420134896556806283000625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9775576884005715808250212454900589458819457889828994485016839102869152940313198268780060315014433375872735716899450375652675327449299696014821529388427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1420134896556806283000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9717083092882299078419549985440839662148998526688013617553750442524888846142999470598557255285026985013844790237964440154298232010178560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1411637283066375647002624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * 1420134896556806283000625 * (9717083092882299078419549985440839662148998526688013617553750442524888846142999470598557255285026985013844790237964440154298232010178560000000000000000000000 : Int) = (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * 9775576884005715808250212454900589458819457889828994485016839102869152940313198268780060315014433375872735716899450375652675327449299696014821529388427734375 * (1411637283066375647002624 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))) = N3.frac (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999) (9717083092882299078419549985440839662148998526688013617553750442524888846142999470598557255285026985013844790237964440154298232010178560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9717083092882299078419549985440839662148998526688013617553750442524888846142999470598557255285026985013844790237964440154298232010178560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * (4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 : Int) = (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * 1 * 9717083092882299078419549985440839662148998526688013617553750442524888846142999470598557255285026985013844790237964440154298232010178560000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2)))) = N3.frac (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999) (4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G000082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G000082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G000082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G000082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1283876629775 : Int) * 549755813888 - (641938314887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G000082P05LogUp - q11EdgeS002G000082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283876629774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (641938314887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1283876629774 : Int) = (1 : Int) * 1099511627776 * (641938314887 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G000082P05LogUp - q11EdgeS002G000082P05LogDown) / q11EdgeS002G000082P05LogDown) = N3.frac (1) (1283876629774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((82164777418695345409160462920623702537598283679760679712128097000414701840870239911503954954516376912448737079043751671080032715337736 : Int) * 4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 - (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * 530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875) * (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 : Int) = (57993431579537623009514061683444003467048517046007633932944640747671846852402641164265264109769173776372310059976976665255881690583911224759094557579441608709 : Int) * 530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 * 4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) = N3.frac (57993431579537623009514061683444003467048517046007633932944640747671846852402641164265264109769173776372310059976976665255881690583911224759094557579441608709) (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G000082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((57993431579537623009514061683444003467048517046007633932944640747671846852402641164265264109769173776372310059976976665255881690583911224759094557579441608709 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000) * (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 : Int) = (317305128419813655931628908811999128871775062363185570859635775843867585343308771663627601647511289940910928692010454828931761880706295286636101632975292340229 : Int) * 374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogK : Rat) * L2.lo)) = N3.frac (317305128419813655931628908811999128871775062363185570859635775843867585343308771663627601647511289940910928692010454828931761880706295286636101632975292340229) (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((82164777418695345409160462920623702537598283679760679712128097000414701840870239911503954954516376912448737079043751671080032715337736 : Int) * 4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 + (34708059079023667348332603947775203361588532238709868247623921699939774233873967605718140526691133435212776305508579437212919089103514294512999 : Int) * 530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875) * (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) = (11598686315908593610122446265643129337611294885465063713381880413476396187268886377899456140156090874002684098905199886561386002363448402859763299756159322111 : Int) * 530033746719025765605685747480931468150234539244919740218482263919749482933555767928759971627128053465111487411866771285533905029296875 * 4858541546441149539209774992720419831074499263344006808776875221262444423071499735299278627642513492506922395118982220077149116005089280000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) = N3.frac (11598686315908593610122446265643129337611294885465063713381880413476396187268886377899456140156090874002684098905199886561386002363448402859763299756159322111) (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283876629774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11598686315908593610122446265643129337611294885465063713381880413476396187268886377899456140156090874002684098905199886561386002363448402859763299756159322111 : Int) * 1283876629774 + (1 : Int) * 74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000) * (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) = (11598686315966871436885571077528128554688643110471720301178016319227006036057145316720896963560793331243577613043741795436339819066948690859763299756159322111 : Int) * 74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 * 1283876629774 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogUp - q11EdgeS002G000082P05LogDown) / q11EdgeS002G000082P05LogDown)) = N3.frac (11598686315966871436885571077528128554688643110471720301178016319227006036057145316720896963560793331243577613043741795436339819066948690859763299756159322111) (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G000082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11598686315966871436885571077528128554688643110471720301178016319227006036057145316720896963560793331243577613043741795436339819066948690859763299756159322111 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000) * (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Int) = (63461025684022078021383362043054347338537782708795202151914790627121651439093535295000806115224517660074910230316132135956122461976257829424352811221807843327 : Int) * 74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogUp - q11EdgeS002G000082P05LogDown) / q11EdgeS002G000082P05LogDown)) + ((q11EdgeS002G000082P05LogK : Rat) * L2.hi)) = N3.frac (63461025684022078021383362043054347338537782708795202151914790627121651439093535295000806115224517660074910230316132135956122461976257829424352811221807843327) (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932567490891 : Int) * 374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 ≤ (317305128419813655931628908811999128871775062363185570859635775843867585343308771663627601647511289940910928692010454828931761880706295286636101632975292340229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260794743136186325688934712854080712127062764686690257355173612673434689342029999336225250728336107608745467478827026768996302604561972879635398994652198600704 rfl
  have hInt114 : (317305128419813655931628908811999128871775062363185570859635775843867585343308771663627601647511289940910928692010454828931761880706295286636101632975292340229 : Int) * 1099511627776 < ((932567490891 : Int)+1) * 374107699075968514519152674439472326992736443277488524275819392037208220576505479618044454328473538923033024424161630945940481932391874560000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113312955939782188830217961585391614865673678590798266920645779363773531234475480281819203600137431314287556945334604176944179327829901680364601005347801399295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogK : Rat) * L2.lo))) = N3.frac (932567490891) 1099511627776 := root129_rdn_cert (932567490891 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932567490893 : Int)-1) * 74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 < (63461025684022078021383362043054347338537782708795202151914790627121651439093535295000806115224517660074910230316132135956122461976257829424352811221807843327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42589944029557439304208335412013038558048511625865121777523913853465743547092026818713030959701694693052445494576800508721904193913407017811581205953749450751 rfl
  have hInt118 : (63461025684022078021383362043054347338537782708795202151914790627121651439093535295000806115224517660074910230316132135956122461976257829424352811221807843327 : Int) * 1099511627776 ≤ (932567490893 : Int) * 74821539815193702903830534887894465398547288655497704855163878407441644115301095923608890865694707784606604884832326189188096386478374912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32231595785636263599622199475881426840498777029632583077639964553975900568209069104895859905993013091554159390255525680466192192564967894188418794046250549248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogUp - q11EdgeS002G000082P05LogDown) / q11EdgeS002G000082P05LogDown)) + ((q11EdgeS002G000082P05LogK : Rat) * L2.hi))) = N3.frac (932567490893) 1099511627776 := root129_rup_cert (932567490893 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G000082P05LogPositive.lo = N3.frac (932567490891) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G000082P05LogPositive.hi = N3.frac (932567490893) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932567490891 : Int) * 1099511627776 = (932567490891 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogK : Rat) * L2.lo))) = q11EdgeS002G000082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932567490893 : Int) * 1099511627776 = (932567490893 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P05LogY * q11EdgeS002G000082P05LogP6) / ((1 : Rat) - (q11EdgeS002G000082P05LogY ^ 2))))) + ((q11EdgeS002G000082P05LogUp - q11EdgeS002G000082P05LogDown) / q11EdgeS002G000082P05LogDown)) + ((q11EdgeS002G000082P05LogK : Rat) * L2.hi))) = q11EdgeS002G000082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G000082P05LogValue : QI := ⟨((932567490891 : Rat) / 1099511627776), ((932567490893 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P05LogValue_exact : logI q11EdgeS002G000082P05LogArgument = q11EdgeS002G000082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P05LogArgument q11EdgeS002G000082P05LogK q11EdgeS002G000082P05LogPositive q11EdgeS002G000082P05LogValue q11EdgeS002G000082P05LogK_exact q11EdgeS002G000082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05LogArgument = N3.frac (3590763829234570557255455694588059374409) (1537564627036363562677718332386006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1537564627036363562677718332386006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1537564627036363562677718332386006249999 rfl
  have hInt7 : (0 : Int) * 1537564627036363562677718332386006250000 < (3590763829234570557255455694588059374409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3590763829234570557255455694588059374408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P05LogPositive.lo = N3.frac (932567490891) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P05LogPositive.hi = N3.frac (932567490893) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P05LogValue.lo = N3.frac (932567490891) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P05LogValue.hi = N3.frac (932567490893) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932567490891 : Int) * 1099511627776 = (932567490891 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P05LogPositive.lo = q11EdgeS002G000082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932567490893 : Int) * 1099511627776 = (932567490893 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P05LogPositive.hi = q11EdgeS002G000082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P05AtanMagnitude : Rat := ((59667258404543258653 : Rat) / 5530108834375000000)
def q11EdgeS002G000082P05AtanReduced : Rat := ((5530108834375000000 : Rat) / 59667258404543258653)
def q11EdgeS002G000082P05AtanRatio : Rat := ((5530108834375000000 : Rat) / 59667258404543258653)
def q11EdgeS002G000082P05AtanDown : Rat := ((101905452485 : Rat) / 1099511627776)
def q11EdgeS002G000082P05AtanUp : Rat := ((50952726243 : Rat) / 549755813888)
def q11EdgeS002G000082P05AtanIndex : Nat := 0
theorem q11EdgeS002G000082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P05AtanArgument = q11EdgeS002G000082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P05AtanArgument = N3.frac (59667258404543258653) (5530108834375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt5 : (0 : Int) * 5530108834375000000 ≤ (59667258404543258653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59667258404543258653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P05AtanMagnitude = N3.frac (59667258404543258653) (5530108834375000000) := rfl
  have hInt8 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59667258404543258653 : Int) * 5530108834375000000 = (59667258404543258653 : Int) * 5530108834375000000 := rfl
  have hBridge11 : q11EdgeS002G000082P05AtanArgument = q11EdgeS002G000082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P05AtanMagnitude = q11EdgeS002G000082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P05AtanMagnitude = N3.frac (59667258404543258653) (5530108834375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt5 : (1 : Int) * 5530108834375000000 < (59667258404543258653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54137149570168258652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5530108834375000000 * (59667258404543258653 : Int) = (5530108834375000000 : Int) * 1 * (59667258404543258653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P05AtanMagnitude) = N3.frac (5530108834375000000) (59667258404543258653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P05AtanReduced = N3.frac (5530108834375000000) (59667258404543258653) := rfl
  have hInt14 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5530108834375000000 : Int) * 59667258404543258653 = (5530108834375000000 : Int) * 59667258404543258653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P05AtanMagnitude) = q11EdgeS002G000082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P05AtanIndex_exact : atIdx q11EdgeS002G000082P05AtanReduced = q11EdgeS002G000082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P05AtanReduced = N3.frac (5530108834375000000) (59667258404543258653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59667258404543258653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59667258404543258652 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5530108834375000000 : Int) * 8 < (1 : Int) * 59667258404543258653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15426387729543258652 rfl
  have hBridge13 : q11EdgeS002G000082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P05AtanIndex]
theorem q11EdgeS002G000082P05AtanRatio_exact : (q11EdgeS002G000082P05AtanReduced - (q11EdgeS002G000082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P05AtanReduced * ((q11EdgeS002G000082P05AtanIndex : Rat) / 4)) = q11EdgeS002G000082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P05AtanReduced = N3.frac (5530108834375000000) (59667258404543258653) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5530108834375000000 : Int) * 1 - (0 : Int) * 59667258404543258653) * (59667258404543258653 : Int) = (5530108834375000000 : Int) * 59667258404543258653 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P05AtanReduced - ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (5530108834375000000) (59667258404543258653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5530108834375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59667258404543258653 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P05AtanReduced * ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P05AtanReduced * ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5530108834375000000 : Int) * 1 * (59667258404543258653 : Int) = (5530108834375000000 : Int) * 59667258404543258653 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P05AtanReduced - ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P05AtanReduced * ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5530108834375000000) (59667258404543258653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P05AtanRatio = N3.frac (5530108834375000000) (59667258404543258653) := rfl
  have hInt35 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59667258404543258653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5530108834375000000 : Int) * 59667258404543258653 = (5530108834375000000 : Int) * 59667258404543258653 := rfl
  have hBridge38 : ((q11EdgeS002G000082P05AtanReduced - ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P05AtanReduced * ((q11EdgeS002G000082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P05AtanDown_exact : rdn q11EdgeS002G000082P05AtanRatio = q11EdgeS002G000082P05AtanDown := by
  have hBridge1 : q11EdgeS002G000082P05AtanRatio = N3.frac (5530108834375000000) (59667258404543258653) := rfl
  have hInt2 : 0 < (59667258404543258653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101905452485 : Int) * 59667258404543258653 ≤ (5530108834375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7694280809643397295 rfl
  have hInt4 : (5530108834375000000 : Int) * 1099511627776 < ((101905452485 : Int)+1) * 59667258404543258653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51972977594899861357 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P05AtanRatio) = N3.frac (101905452485) 1099511627776 := root129_rdn_cert (101905452485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101905452485 : Int) * 1099511627776 = (101905452485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P05AtanRatio) = q11EdgeS002G000082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P05AtanUp_exact : rup q11EdgeS002G000082P05AtanRatio = q11EdgeS002G000082P05AtanUp := by
  have hBridge1 : q11EdgeS002G000082P05AtanRatio = N3.frac (5530108834375000000) (59667258404543258653) := rfl
  have hInt2 : 0 < (59667258404543258653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101905452486 : Int)-1) * 59667258404543258653 < (5530108834375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7694280809643397294 rfl
  have hInt4 : (5530108834375000000 : Int) * 1099511627776 ≤ (101905452486 : Int) * 59667258404543258653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51972977594899861358 rfl
  have hBridge5 : (rup q11EdgeS002G000082P05AtanRatio) = N3.frac (101905452486) 1099511627776 := root129_rup_cert (101905452486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P05AtanUp = N3.frac (50952726243) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101905452486 : Int) * 549755813888 = (50952726243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P05AtanRatio) = q11EdgeS002G000082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P05AtanH0 : Rat := ((1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G000082P05AtanH1 : Rat := ((490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G000082P05AtanH2 : Rat := ((1216962099801151085197924176510465508977731723378684691582691481714442230893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G000082P05AtanH3 : Rat := ((143728770630599217109718726459655569150167970094799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G000082P05AtanH4 : Rat := ((13204721524545367587690911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P05AtanP1 : Rat := ((10384721246172592675225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082P05AtanP2 : Rat := ((107842435360708446158655858892241322328800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082P05AtanP3 : Rat := ((1119913629729343488857124393214411774023362082952597976934402015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082P05AtanP4 : Rat := ((11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082P05AtanP5 : Rat := ((120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082P05AtanP6 : Rat := ((1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082P05AtanH6_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 6 0 = q11EdgeS002G000082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P05AtanH5_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 5 1 = q11EdgeS002G000082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10384721246172592675225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH6)) = q11EdgeS002G000082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P05AtanDown ^ 2) 5 0 q11EdgeS002G000082P05AtanH6 q11EdgeS002G000082P05AtanH5 q11EdgeS002G000082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfe51df7c6dcd62b : q11EdgeS002G000082P05AtanH4 = N3.frac (13204721524545367587690911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanH4_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 4 2 = q11EdgeS002G000082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH4 = N3.frac (13204721524545367587690911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfe51df7c6dcd62b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10384721246172592675225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10384721246172592675225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH5) = N3.frac (-10384721246172592675225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10384721246172592675225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204721524545367587690911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH5)) = N3.frac (13204721524545367587690911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204721524545367587690911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204721524545367587690911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH5)) = q11EdgeS002G000082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P05AtanDown ^ 2) 4 1 q11EdgeS002G000082P05AtanH5 q11EdgeS002G000082P05AtanH4 q11EdgeS002G000082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6bb9556e2576555 : q11EdgeS002G000082P05AtanH3 = N3.frac (143728770630599217109718726459655569150167970094799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanH3_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 3 3 = q11EdgeS002G000082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH3 = N3.frac (143728770630599217109718726459655569150167970094799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6bb9556e2576555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P05AtanH4 = N3.frac (13204721524545367587690911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfe51df7c6dcd62b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10384721246172592675225 : Int) * (13204721524545367587690911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-137127352165738827492295997036635685109907379975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH4) = N3.frac (-137127352165738827492295997036635685109907379975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-137127352165738827492295997036635685109907379975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143728770630599217109718726459655569150167970094799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH4)) = N3.frac (143728770630599217109718726459655569150167970094799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143728770630599217109718726459655569150167970094799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143728770630599217109718726459655569150167970094799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH4)) = q11EdgeS002G000082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P05AtanDown ^ 2) 3 2 q11EdgeS002G000082P05AtanH4 q11EdgeS002G000082P05AtanH3 q11EdgeS002G000082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e654f5d8baba1368 : q11EdgeS002G000082P05AtanH2 = N3.frac (1216962099801151085197924176510465508977731723378684691582691481714442230893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanH2_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 2 4 = q11EdgeS002G000082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH2 = N3.frac (1216962099801151085197924176510465508977731723378684691582691481714442230893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e654f5d8baba1368
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P05AtanH3 = N3.frac (143728770630599217109718726459655569150167970094799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6bb9556e2576555
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10384721246172592675225 : Int) * (143728770630599217109718726459655569150167970094799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1492583218053851040660198300875404498142923431223849279116323156268654775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH3) = N3.frac (-1492583218053851040660198300875404498142923431223849279116323156268654775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1492583218053851040660198300875404498142923431223849279116323156268654775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216962099801151085197924176510465508977731723378684691582691481714442230893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH3)) = N3.frac (1216962099801151085197924176510465508977731723378684691582691481714442230893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216962099801151085197924176510465508977731723378684691582691481714442230893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216962099801151085197924176510465508977731723378684691582691481714442230893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH3)) = q11EdgeS002G000082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P05AtanDown ^ 2) 2 3 q11EdgeS002G000082P05AtanH3 q11EdgeS002G000082P05AtanH2 q11EdgeS002G000082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28dbf13f675b6097 : q11EdgeS002G000082P05AtanH1 = N3.frac (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanH1_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 1 5 = q11EdgeS002G000082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH1 = N3.frac (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28dbf13f675b6097
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P05AtanH2 = N3.frac (1216962099801151085197924176510465508977731723378684691582691481714442230893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e654f5d8baba1368
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10384721246172592675225 : Int) * (1216962099801151085197924176510465508977731723378684691582691481714442230893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2527562434718364958832590683446801388934380143212675958660802092537039900465817881365308002145185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH2) = N3.frac (-2527562434718364958832590683446801388934380143212675958660802092537039900465817881365308002145185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2527562434718364958832590683446801388934380143212675958660802092537039900465817881365308002145185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH2)) = N3.frac (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH2)) = q11EdgeS002G000082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P05AtanDown ^ 2) 1 4 q11EdgeS002G000082P05AtanH2 q11EdgeS002G000082P05AtanH1 q11EdgeS002G000082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d66d9e7c7ed6bac0 : q11EdgeS002G000082P05AtanH0 = N3.frac (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanH0_exact : hsum (-q11EdgeS002G000082P05AtanDown ^ 2) 0 6 = q11EdgeS002G000082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge8 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (-10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P05AtanH0 = N3.frac (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d66d9e7c7ed6bac0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P05AtanH1 = N3.frac (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28dbf13f675b6097
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10384721246172592675225 : Int) * (490885442863011864074417423441719737084290364521174113899105809314395716754862149173938934080203871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5097708487936361604216402843109323168071922277574182752806667864865095420800525414186828012101309751668830576809290795975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH1) = N3.frac (-5097708487936361604216402843109323168071922277574182752806667864865095420800525414186828012101309751668830576809290795975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5097708487936361604216402843109323168071922277574182752806667864865095420800525414186828012101309751668830576809290795975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH1)) = N3.frac (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P05AtanDown ^ 2)) * q11EdgeS002G000082P05AtanH1)) = q11EdgeS002G000082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P05AtanDown ^ 2) 0 5 q11EdgeS002G000082P05AtanH1 q11EdgeS002G000082P05AtanH0 q11EdgeS002G000082P05AtanH1_exact hBridge33
theorem q11EdgeS002G000082P05AtanP0_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df409138366609b4 : q11EdgeS002G000082P05AtanP1 = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanP1_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP1 = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df409138366609b4
  have hBridge2 : q11EdgeS002G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge10 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10384721246172592675225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05AtanP0 * (q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10384721246172592675225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10384721246172592675225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P05AtanP0 * (q11EdgeS002G000082P05AtanDown ^ 2)) = q11EdgeS002G000082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05AtanDown ^ 2) 0 q11EdgeS002G000082P05AtanP0 q11EdgeS002G000082P05AtanP1 q11EdgeS002G000082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_849c5b630ffc0a1b : q11EdgeS002G000082P05AtanP2 = N3.frac (107842435360708446158655858892241322328800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanP2_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP2 = N3.frac (107842435360708446158655858892241322328800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_849c5b630ffc0a1b
  have hBridge2 : q11EdgeS002G000082P05AtanP1 = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df409138366609b4
  have hBridge3 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge10 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10384721246172592675225 : Int) * (10384721246172592675225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (107842435360708446158655858892241322328800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05AtanP1 * (q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (107842435360708446158655858892241322328800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107842435360708446158655858892241322328800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (107842435360708446158655858892241322328800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P05AtanP1 * (q11EdgeS002G000082P05AtanDown ^ 2)) = q11EdgeS002G000082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05AtanDown ^ 2) 1 q11EdgeS002G000082P05AtanP1 q11EdgeS002G000082P05AtanP2 q11EdgeS002G000082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_92f639294b16e028 : q11EdgeS002G000082P05AtanP3 = N3.frac (1119913629729343488857124393214411774023362082952597976934402015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanP3_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP3 = N3.frac (1119913629729343488857124393214411774023362082952597976934402015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92f639294b16e028
  have hBridge2 : q11EdgeS002G000082P05AtanP2 = N3.frac (107842435360708446158655858892241322328800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_849c5b630ffc0a1b
  have hBridge3 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge10 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107842435360708446158655858892241322328800625 : Int) * (10384721246172592675225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1119913629729343488857124393214411774023362082952597976934402015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05AtanP2 * (q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (1119913629729343488857124393214411774023362082952597976934402015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119913629729343488857124393214411774023362082952597976934402015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1119913629729343488857124393214411774023362082952597976934402015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P05AtanP2 * (q11EdgeS002G000082P05AtanDown ^ 2)) = q11EdgeS002G000082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05AtanDown ^ 2) 2 q11EdgeS002G000082P05AtanP2 q11EdgeS002G000082P05AtanP3 q11EdgeS002G000082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ccbf44978f0d215 : q11EdgeS002G000082P05AtanP4 = N3.frac (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanP4_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP4 = N3.frac (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ccbf44978f0d215
  have hBridge2 : q11EdgeS002G000082P05AtanP3 = N3.frac (1119913629729343488857124393214411774023362082952597976934402015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92f639294b16e028
  have hBridge3 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge10 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1119913629729343488857124393214411774023362082952597976934402015625 : Int) * (10384721246172592675225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05AtanP3 * (q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P05AtanP3 * (q11EdgeS002G000082P05AtanDown ^ 2)) = q11EdgeS002G000082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05AtanDown ^ 2) 3 q11EdgeS002G000082P05AtanP3 q11EdgeS002G000082P05AtanP4 q11EdgeS002G000082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_792cbc8935480973 : q11EdgeS002G000082P05AtanP5 = N3.frac (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanP5_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP5 = N3.frac (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_792cbc8935480973
  have hBridge2 : q11EdgeS002G000082P05AtanP4 = N3.frac (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ccbf44978f0d215
  have hBridge3 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge10 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11629990864528579447742271430103346259918439288292088845512919811669192756962351000390625 : Int) * (10384721246172592675225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05AtanP4 * (q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P05AtanP4 * (q11EdgeS002G000082P05AtanDown ^ 2)) = q11EdgeS002G000082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05AtanDown ^ 2) 4 q11EdgeS002G000082P05AtanP4 q11EdgeS002G000082P05AtanP5 q11EdgeS002G000082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c7a25227a2a1326 : q11EdgeS002G000082P05AtanP6 = N3.frac (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanP6_exact : (q11EdgeS002G000082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P05AtanP6 = N3.frac (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c7a25227a2a1326
  have hBridge2 : q11EdgeS002G000082P05AtanP5 = N3.frac (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_792cbc8935480973
  have hBridge3 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101905452485 : Int) * (101905452485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10384721246172592675225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P05AtanDown ^ 2) = (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanDown) := pow_two q11EdgeS002G000082P05AtanDown
  have hBridge10 : (q11EdgeS002G000082P05AtanDown ^ 2) = N3.frac (10384721246172592675225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120774213223663098001319410937847815593509277833511795714790706770785841314493130006506203140481622988759765625 : Int) * (10384721246172592675225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P05AtanP5 * (q11EdgeS002G000082P05AtanDown ^ 2)) = N3.frac (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P05AtanP5 * (q11EdgeS002G000082P05AtanDown ^ 2)) = q11EdgeS002G000082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P05AtanDown ^ 2) 5 q11EdgeS002G000082P05AtanP5 q11EdgeS002G000082P05AtanP6 q11EdgeS002G000082P05AtanP5_exact hBridge19
def q11EdgeS002G000082P05AtanSeries : QI := ⟨((2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Rat) / (9009 * 2 ^ 520)), ((2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G000082P05AtanShifted : QI := ⟨((2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Rat) / (9009 * 2 ^ 520)), ((2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G000082P05AtanPositive : QI := ⟨((4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G000082P05AtanValue : QI := ⟨((1625493669603 : Rat) / 1099511627776), ((1625493669605 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_70f72ae4c34b83a6 : q11EdgeS002G000082P05AtanSeries.lo = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3083d752175b3b06 : q11EdgeS002G000082P05AtanSeries.hi = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanSeries_exact : atser q11EdgeS002G000082P05AtanRatio = q11EdgeS002G000082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P05AtanRatio q11EdgeS002G000082P05AtanDown q11EdgeS002G000082P05AtanUp q11EdgeS002G000082P05AtanH0 q11EdgeS002G000082P05AtanP6 q11EdgeS002G000082P05AtanSeries
    q11EdgeS002G000082P05AtanDown_exact q11EdgeS002G000082P05AtanUp_exact q11EdgeS002G000082P05AtanH0_exact q11EdgeS002G000082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05AtanDown = N3.frac (101905452485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P05AtanUp = N3.frac (50952726243) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082P05AtanH0 = N3.frac (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d66d9e7c7ed6bac0
  have hBridge7 : q11EdgeS002G000082P05AtanP6 = N3.frac (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c7a25227a2a1326
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101905452485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101905452485 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (101905452485 : Int) * (1784401457026291291027335583354977905742414192153077711638840266217803706636870422464157401811034207433412067600304722113593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (181840237893157496553555453125730457861858398107645120589924368229563146287740477985523068725815399374315207256268460830867880234128605 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanH0) = N3.frac (181840237893157496553555453125730457861858398107645120589924368229563146287740477985523068725815399374315207256268460830867880234128605) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101905452485 : Int) * (1254206538053553068318948408156632063822090177912993033158142402024945197597139824127625785856458060179508577082497876804062744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) = N3.frac (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) / (13 : Rat)) = N3.frac (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((181840237893157496553555453125730457861858398107645120589924368229563146287740477985523068725815399374315207256268460830867880234128605 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanH0) - ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) / (13 : Rat))) = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((181840237893157496553555453125730457861858398107645120589924368229563146287740477985523068725815399374315207256268460830867880234128605 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (127810484769992696589002555832572055217449498118697708004633110040416820618464268519539026096456071882018181872530447309769799627981173095703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2857807662240848065367302105363707929094661025434625397803031693681355999027405785315203942919312143373736707179201978781282087934571634486245140763752855203865 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanH0) + ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) / (13 : Rat))) = N3.frac (2857807662240848065367302105363707929094661025434625397803031693681355999027405785315203942919312143373736707179201978781282087934571634486245140763752855203865) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50952726243 : Int) * 1099511627776 - (101905452485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082P05AtanUp - q11EdgeS002G000082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2857807662240848065367302105363707929094661025434625397803031693681355999027405785315203942919312143373736707179201978781282087934571634486245140763752855203865 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanH0) + ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P05AtanUp - q11EdgeS002G000082P05AtanDown)) = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P05AtanSeries.lo = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70f72ae4c34b83a6
  have hBridge52 : q11EdgeS002G000082P05AtanSeries.hi = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3083d752175b3b06
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanH0) - ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) / (13 : Rat))) = q11EdgeS002G000082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanH0) + ((q11EdgeS002G000082P05AtanDown * q11EdgeS002G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P05AtanUp - q11EdgeS002G000082P05AtanDown)) = q11EdgeS002G000082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_932dab18d2a94659 : q11EdgeS002G000082P05AtanShifted.lo = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bc642d0aaafd275 : q11EdgeS002G000082P05AtanShifted.hi = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanShifted_exact : atanS q11EdgeS002G000082P05AtanReduced = q11EdgeS002G000082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P05AtanReduced q11EdgeS002G000082P05AtanRatio q11EdgeS002G000082P05AtanIndex q11EdgeS002G000082P05AtanSeries q11EdgeS002G000082P05AtanShifted
    q11EdgeS002G000082P05AtanIndex_exact q11EdgeS002G000082P05AtanRatio_exact q11EdgeS002G000082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05AtanSeries.lo = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70f72ae4c34b83a6
  have hBridge5 : q11EdgeS002G000082P05AtanSeries.hi = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3083d752175b3b06
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P05AtanSeries.lo) = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P05AtanSeries.hi) = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P05AtanShifted.lo = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_932dab18d2a94659
  have hBridge17 : q11EdgeS002G000082P05AtanShifted.hi = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bc642d0aaafd275
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P05AtanSeries.lo) = q11EdgeS002G000082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P05AtanSeries.hi) = q11EdgeS002G000082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0135aef92266f2ed : q11EdgeS002G000082P05AtanPositive.lo = N3.frac (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cf4b5ee2f4e57cb : q11EdgeS002G000082P05AtanPositive.hi = N3.frac (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P05AtanPositive_exact : atanP q11EdgeS002G000082P05AtanMagnitude = q11EdgeS002G000082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P05AtanMagnitude q11EdgeS002G000082P05AtanReduced q11EdgeS002G000082P05AtanShifted q11EdgeS002G000082P05AtanPositive
    q11EdgeS002G000082P05AtanReduced_exact q11EdgeS002G000082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05AtanMagnitude = N3.frac (59667258404543258653) (5530108834375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt7 : (1 : Int) * 5530108834375000000 < (59667258404543258653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54137149570168258652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P05AtanShifted.lo = N3.frac (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_932dab18d2a94659
  have hBridge24 : q11EdgeS002G000082P05AtanShifted.hi = N3.frac (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bc642d0aaafd275
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2857807662268971898057098879376224738537867660683114518470300418779446144076670759310231211390975981056235706347380859603754840200236725299139848926077223399449 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P05AtanShifted.hi) = N3.frac (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2857807662240670920035410895486235571552277080566094012798639178658061577536889767601826751443144062283567019063573501581206760734600293543960758857842210672615 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P05AtanShifted.lo) = N3.frac (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P05AtanPositive.lo = N3.frac (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0135aef92266f2ed
  have hBridge46 : q11EdgeS002G000082P05AtanPositive.hi = N3.frac (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf4b5ee2f4e57cb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P05AtanShifted.hi) = q11EdgeS002G000082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P05AtanShifted.lo) = q11EdgeS002G000082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P05AtanValue_exact : atanI q11EdgeS002G000082P05AtanArgument = q11EdgeS002G000082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P05AtanArgument q11EdgeS002G000082P05AtanMagnitude q11EdgeS002G000082P05AtanPositive q11EdgeS002G000082P05AtanValue
    q11EdgeS002G000082P05AtanMagnitude_exact q11EdgeS002G000082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05AtanArgument = N3.frac (59667258404543258653) (5530108834375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt7 : (0 : Int) * 5530108834375000000 ≤ (59667258404543258653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59667258404543258653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P05AtanPositive.lo = N3.frac (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0135aef92266f2ed
  have hBridge10 : q11EdgeS002G000082P05AtanPositive.hi = N3.frac (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf4b5ee2f4e57cb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625493669603 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1766640185488649898375471876663956897377308665153014742009298968415355934541876452989474819886865480504509385908197533219282371127782141652294362233221822400112748749737951232 rfl
  have hInt13 : (4359732818818608871424634191941161285992489454643235504747121626202267290692909687124367901710485284603953511490599513344273202844578872494512428349153429407210224760638186807 : Int) * 1099511627776 < ((1625493669603 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1182357413164984312319410721208027178854664154127182326836198225102451002639094853504863206289541574672724427822321334752921455294406008949449308272047015999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P05AtanPositive.lo) = N3.frac (1625493669603) 1099511627776 := root129_rdn_cert (1625493669603 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625493669605 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1785215236054251377239379839996292201121029448012443860828682878341171094988114551628690689089137585501815089588271156181953148783454253347089620592532907705878453218101428223 rfl
  have hInt17 : (4359732818821307863026225339286730975198733965376299315515975013717226832263846633513366968663753872403655110305621502044856111059047929518545037339151162603192461484746562249 : Int) * 1099511627776 ≤ (1625493669605 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1163782362599382833455502757875691875110943371267753208016814315176635842192856754865647337087269469675418724142247711790250677638733897254654049912735930694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G000082P05AtanPositive.hi) = N3.frac (1625493669605) 1099511627776 := root129_rup_cert (1625493669605 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P05AtanValue.lo = N3.frac (1625493669603) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082P05AtanValue.hi = N3.frac (1625493669605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625493669603 : Int) * 1099511627776 = (1625493669603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P05AtanPositive.lo) = q11EdgeS002G000082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625493669605 : Int) * 1099511627776 = (1625493669605 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P05AtanPositive.hi) = q11EdgeS002G000082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P05 : EV := ⟨⟨((-367157599257 : Rat) / 549755813888), ((-45894699907 : Rat) / 68719476736)⟩, ⟨((932567490891 : Rat) / 2199023255552), ((932567490893 : Rat) / 2199023255552)⟩, ⟨((1625493669603 : Rat) / 1099511627776), ((1625493669605 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082P05AtU_exact : edge q11EdgeS002G000082P05U q11EdgeS002G000082Y = q11EdgeS002G000082P05 := by
  refine q11Edge082_exact q11EdgeS002G000082P05U q11EdgeS002G000082Y q11EdgeS002G000082P05LogArgument q11EdgeS002G000082P05AtanArgument q11EdgeS002G000082P05LogValue q11EdgeS002G000082P05AtanValue q11EdgeS002G000082P05
    q11EdgeS002G000082P05LogArgument_exact q11EdgeS002G000082P05AtanArgument_exact q11EdgeS002G000082P05LogValue_exact q11EdgeS002G000082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P05U = N3.frac (59667258404543258653) (39211791938603922500) := rfl
  have hBridge5 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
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
  have hInt17 : 0 < (39211791938603922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39211791938603922499 rfl
  have hInt18 : (0 : Int) * 39211791938603922500 ≤ (59667258404543258653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59667258404543258653 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P05LogValue.lo = N3.frac (932567490891) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P05LogValue.hi = N3.frac (932567490893) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (932567490891 : Int) * (2199023255552 : Int) = (932567490891 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) = N3.frac (932567490891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (932567490893 : Int) * (2199023255552 : Int) = (932567490893 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) = N3.frac (932567490893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P05AtanValue.lo = N3.frac (1625493669603) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082P05AtanValue.hi = N3.frac (1625493669605) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((932567490891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266455764661 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1266455764661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59667258404543258653 : Int) * (-1266455764661 : Int) * (86227642364856466961827102720000 : Int) = (-75565943367951311513837819861633 : Int) * 39211791938603922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75565943367951311513837819861633) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1625493669603 : Int) * (1077845529560705837022838784 : Int) = (224728922562304692475078125 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.lo) = N3.frac (224728922562304692475078125) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75565943367951311513837819861633 : Int) * 1077845529560705837022838784 + (224728922562304692475078125 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (-57587629562966936115831569861633 : Int) * 86227642364856466961827102720000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.lo)) = N3.frac (-57587629562966936115831569861633) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((932567490893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266455764659 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1266455764659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59667258404543258653 : Int) * (-1266455764659 : Int) * (86227642364856466961827102720000 : Int) = (-75565943367831976997028733344327 : Int) * 39211791938603922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75565943367831976997028733344327) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1625493669605 : Int) * (1077845529560705837022838784 : Int) = (224728922562581197916796875 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.hi) = N3.frac (224728922562581197916796875) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75565943367831976997028733344327 : Int) * 1077845529560705837022838784 + (224728922562581197916796875 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (-57587629562825481163684983344327 : Int) * 86227642364856466961827102720000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.hi)) = N3.frac (-57587629562825481163684983344327) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-734315198514 : Int) * 86227642364856466961827102720000 ≤ (-57587629562966936115831569861633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4697537405379131568706438561792 rfl
  have hInt80 : (-57587629562966936115831569861633 : Int) * 1099511627776 < ((-734315198514 : Int)+1) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81530104959477335393120664158207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.lo))) = N3.frac (-734315198514) 1099511627776 := root129_rdn_cert (-734315198514 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-734315198512 : Int)-1) * 86227642364856466961827102720000 < (-57587629562825481163684983344327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74001259732192191612014190133247 rfl
  have hInt84 : (-57587629562825481163684983344327 : Int) * 1099511627776 ≤ (-734315198512 : Int) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12226382632664275349812912586752 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.hi))) = N3.frac (-734315198512) 1099511627776 := root129_rup_cert (-734315198512 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P05.g.lo = N3.frac (-367157599257) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-734315198514 : Int) * 549755813888 = (-367157599257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.lo))) = q11EdgeS002G000082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P05.g.hi = N3.frac (-45894699907) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-734315198512 : Int) * 68719476736 = (-45894699907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P05AtanValue.hi))) = q11EdgeS002G000082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P05.l.lo = N3.frac (932567490891) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932567490891 : Int) * 2199023255552 = (932567490891 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.lo) = q11EdgeS002G000082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P05.l.hi = N3.frac (932567490893) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (932567490893 : Int) * 2199023255552 = (932567490893 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P05LogValue.hi) = q11EdgeS002G000082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P05.a.lo = N3.frac (1625493669603) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1625493669603 : Int) * 1099511627776 = (1625493669603 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082P05AtanValue.lo = q11EdgeS002G000082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P05.a.hi = N3.frac (1625493669605) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1625493669605 : Int) * 1099511627776 = (1625493669605 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082P05AtanValue.hi = q11EdgeS002G000082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P05_exact : edge (q11EdgeS002G000082X - pinnedEdge 5) q11EdgeS002G000082Y = q11EdgeS002G000082P05 := by
  rw [q11EdgeS002G000082P05U_exact]
  exact q11EdgeS002G000082P05AtU_exact

end Li2Lean.P0.Q11Data
end
