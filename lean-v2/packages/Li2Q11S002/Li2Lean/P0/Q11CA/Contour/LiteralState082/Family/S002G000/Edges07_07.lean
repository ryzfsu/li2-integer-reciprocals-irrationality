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
def q11EdgeS002G000082P07U : Rat := ((12466077604973069507 : Rat) / 9802947984650980625)
def q11EdgeS002G000082P07LogArgument : Rat := ((157314472335713127117495445783953223049 : Rat) / 96097789189772722667357395774125390625)
def q11EdgeS002G000082P07AtanArgument : Rat := ((12466077604973069507 : Rat) / 1382527208593750000)
theorem q11EdgeS002G000082P07U_exact : q11EdgeS002G000082X - pinnedEdge 7 = q11EdgeS002G000082P07U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (36 : Int) * 78423583877207845000) * (9802947984650980625 : Int) = (12466077604973069507 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 7) = N3.frac (12466077604973069507) (9802947984650980625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P07U = N3.frac (12466077604973069507) (9802947984650980625) := rfl
  have hInt9 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12466077604973069507 : Int) * 9802947984650980625 = (12466077604973069507 : Int) * 9802947984650980625 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 7) = q11EdgeS002G000082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P07LogArgument_exact : q11EdgeS002G000082P07U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P07LogArgument := by
  have hBridge1 : q11EdgeS002G000082P07U = N3.frac (12466077604973069507) (9802947984650980625) := rfl
  have hInt2 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12466077604973069507 : Int) * (12466077604973069507 : Int) * (96097789189772722667357395774125390625 : Int) = (155403090853211100793642906721453223049 : Int) * 9802947984650980625 * 9802947984650980625 := rfl
  have hBridge6 : (q11EdgeS002G000082P07U * q11EdgeS002G000082P07U) = N3.frac (155403090853211100793642906721453223049) (96097789189772722667357395774125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07U ^ 2) = (q11EdgeS002G000082P07U * q11EdgeS002G000082P07U) := pow_two q11EdgeS002G000082P07U
  have hBridge8 : (q11EdgeS002G000082P07U ^ 2) = N3.frac (155403090853211100793642906721453223049) (96097789189772722667357395774125390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((155403090853211100793642906721453223049 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 96097789189772722667357395774125390625) * (96097789189772722667357395774125390625 : Int) = (157314472335713127117495445783953223049 : Int) * 96097789189772722667357395774125390625 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P07U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P07LogArgument = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := rfl
  have hInt23 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157314472335713127117495445783953223049 : Int) * 96097789189772722667357395774125390625 = (157314472335713127117495445783953223049 : Int) * 96097789189772722667357395774125390625 := rfl
  have hBridge26 : ((q11EdgeS002G000082P07U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P07AtanArgument_exact : q11EdgeS002G000082P07U / q11EdgeS002G000082Y = q11EdgeS002G000082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P07U = N3.frac (12466077604973069507) (9802947984650980625) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1382527208593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12466077604973069507 : Int) * 15684716775441569 * (1382527208593750000 : Int) = (12466077604973069507 : Int) * 9802947984650980625 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P07U / q11EdgeS002G000082Y) = N3.frac (12466077604973069507) (1382527208593750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P07AtanArgument = N3.frac (12466077604973069507) (1382527208593750000) := rfl
  have hInt10 : (1382527208593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1382527208593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12466077604973069507 : Int) * 1382527208593750000 = (12466077604973069507 : Int) * 1382527208593750000 := rfl
  have hBridge13 : (q11EdgeS002G000082P07U / q11EdgeS002G000082Y) = q11EdgeS002G000082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P07LogK : Int := 1
def q11EdgeS002G000082P07LogDown : Rat := ((224990987057 : Rat) / 274877906944)
def q11EdgeS002G000082P07LogUp : Rat := ((899963948229 : Rat) / 1099511627776)
def q11EdgeS002G000082P07LogY : Rat := ((-49886919887 : Rat) / 499868894001)
theorem q11EdgeS002G000082P07LogK_exact : logRed q11EdgeS002G000082P07LogArgument = q11EdgeS002G000082P07LogK := by
  have hBridge1 : q11EdgeS002G000082P07LogArgument = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := rfl
  have hInt2 : (96097789189772722667357395774125390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44785770144696518568565202221591603676 : Int) * 157314472335713127117495445783953223049 + (73315420238734113354964024004995571741 : Int) * 96097789189772722667357395774125390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P07LogArgument.num = (157314472335713127117495445783953223049 : Int) ∧ q11EdgeS002G000082P07LogArgument.den = (96097789189772722667357395774125390625 : Nat) := N3.canonical hInt2 (-44785770144696518568565202221591603676) (73315420238734113354964024004995571741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157314472335713127117495445783953223049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157314472335713127117495445783953223049 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157314472335713127117495445783953223049 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96097789189772722667357395774125390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96097789189772722667357395774125390625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96097789189772722667357395774125390625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157314472335713127117495445783953223049 : Int) * 1 * (96097789189772722667357395774125390625 : Int) = (157314472335713127117495445783953223049 : Int) * 96097789189772722667357395774125390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P07LogArgument / pow2z (0 : Int)) = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96097789189772722667357395774125390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96097789189772722667357395774125390624 rfl
  have hInt41 : (4 : Int) * 96097789189772722667357395774125390625 < (157314472335713127117495445783953223049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87552260248048490683056754255358106646 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157314472335713127117495445783953223049 : Int) - (Nat.log2 96097789189772722667357395774125390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G000082P07LogDown_exact : rdn (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK) = q11EdgeS002G000082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogArgument = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := rfl
  have hInt10 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192195578379545445334714791548250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157314472335713127117495445783953223049 : Int) * 1 * (192195578379545445334714791548250781250 : Int) = (157314472335713127117495445783953223049 : Int) * 96097789189772722667357395774125390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK) = N3.frac (157314472335713127117495445783953223049) (192195578379545445334714791548250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192195578379545445334714791548250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899963948228 : Int) * 192195578379545445334714791548250781250 ≤ (157314472335713127117495445783953223049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142707835344157610105386634012038684024 rfl
  have hInt18 : (157314472335713127117495445783953223049 : Int) * 1099511627776 < ((899963948228 : Int)+1) * 192195578379545445334714791548250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49487743035387835229328157536212097225 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK)) = N3.frac (899963948228) 1099511627776 := root129_rdn_cert (899963948228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P07LogDown = N3.frac (224990987057) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899963948228 : Int) * 274877906944 = (224990987057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK)) = q11EdgeS002G000082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P07LogUp_exact : rup (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK) = q11EdgeS002G000082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogArgument = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := rfl
  have hInt10 : (96097789189772722667357395774125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192195578379545445334714791548250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157314472335713127117495445783953223049 : Int) * 1 * (192195578379545445334714791548250781250 : Int) = (157314472335713127117495445783953223049 : Int) * 96097789189772722667357395774125390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK) = N3.frac (157314472335713127117495445783953223049) (192195578379545445334714791548250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192195578379545445334714791548250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899963948229 : Int)-1) * 192195578379545445334714791548250781250 < (157314472335713127117495445783953223049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142707835344157610105386634012038684023 rfl
  have hInt18 : (157314472335713127117495445783953223049 : Int) * 1099511627776 ≤ (899963948229 : Int) * 192195578379545445334714791548250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49487743035387835229328157536212097226 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK)) = N3.frac (899963948229) 1099511627776 := root129_rup_cert (899963948229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P07LogUp = N3.frac (899963948229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899963948229 : Int) * 1099511627776 = (899963948229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P07LogArgument / pow2z q11EdgeS002G000082P07LogK)) = q11EdgeS002G000082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P07LogY_exact : logCoordinate q11EdgeS002G000082P07LogDown = q11EdgeS002G000082P07LogY := by
  have hBridge1 : q11EdgeS002G000082P07LogDown = N3.frac (224990987057) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((224990987057 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49886919887 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P07LogDown - (1 : Rat)) = N3.frac (-49886919887) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((224990987057 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (499868894001 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P07LogDown + (1 : Rat)) = N3.frac (499868894001) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49886919887 : Int) * 274877906944 * (499868894001 : Int) = (-49886919887 : Int) * 274877906944 * (499868894001 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P07LogDown - (1 : Rat)) / (q11EdgeS002G000082P07LogDown + (1 : Rat))) = N3.frac (-49886919887) (499868894001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P07LogDown = ((q11EdgeS002G000082P07LogDown - (1 : Rat)) / (q11EdgeS002G000082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P07LogDown = N3.frac (-49886919887) (499868894001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt23 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49886919887 : Int) * 499868894001 = (-49886919887 : Int) * 499868894001 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P07LogDown = q11EdgeS002G000082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P07LogH0 : Rat := ((17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372 : Rat) / 17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685)
def q11EdgeS002G000082P07LogH1 : Rat := ((23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023 : Rat) / 71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685)
def q11EdgeS002G000082P07LogH2 : Rat := ((57611718729917776776558825709850866895230330834485998347650205781862112 : Rat) / 286007951790710679843359226242025583669031583323367740122397842145006685)
def q11EdgeS002G000082P07LogH3 : Rat := ((230714275982601137962983611753729582827067907965 : Rat) / 1602484801331969709244251356416736248962217117359)
def q11EdgeS002G000082P07LogH4 : Rat := ((102628013558145196907516 : Rat) / 916186007695870903889337)
def q11EdgeS002G000082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P07LogP1 : Rat := ((2488704775811956092769 : Rat) / 249868911189782973788001)
def q11EdgeS002G000082P07LogP2 : Rat := ((6193651461149238635988379240534700934087361 : Rat) / 62434472779167651009516286613639074634891576001)
def q11EdgeS002G000082P07LogP3 : Rat := ((15414169971076810221366509865705883244493722984650283242466392609 : Rat) / 15600433734038764355092321431383213654674449999456422188494427753364001)
def q11EdgeS002G000082P07LogP4 : Rat := ((38361318422196098712676416694791313686632860716761639658791487006485176372597979944321 : Rat) / 3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001)
def q11EdgeS002G000082P07LogP5 : Rat := ((95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849 : Rat) / 974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001)
def q11EdgeS002G000082P07LogP6 : Rat := ((237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881 : Rat) / 243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001)
theorem q11EdgeS002G000082P07LogH6_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 6 0 = q11EdgeS002G000082P07LogH6 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P07LogH5_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 5 1 = q11EdgeS002G000082P07LogH5 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2488704775811956092769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 249868911189782973788001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH6)) = q11EdgeS002G000082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 5 0 q11EdgeS002G000082P07LogH6 q11EdgeS002G000082P07LogH5 q11EdgeS002G000082P07LogH6_exact hBridge32
theorem q11EdgeS002G000082P07LogH4_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 4 2 = q11EdgeS002G000082P07LogH4 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH4 = N3.frac (102628013558145196907516) (916186007695870903889337) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2748558023087612711668011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2488704775811956092769 : Int) * (1 : Int) * (2748558023087612711668011 : Int) = (2488704775811956092769 : Int) * 249868911189782973788001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH5) = N3.frac (2488704775811956092769) (2748558023087612711668011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2748558023087612711668011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (916186007695870903889337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2748558023087612711668011 + (2488704775811956092769 : Int) * 9) * (916186007695870903889337 : Int) = (102628013558145196907516 : Int) * 9 * 2748558023087612711668011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH5)) = N3.frac (102628013558145196907516) (916186007695870903889337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (916186007695870903889337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (916186007695870903889337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102628013558145196907516 : Int) * 916186007695870903889337 = (102628013558145196907516 : Int) * 916186007695870903889337 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH5)) = q11EdgeS002G000082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 4 1 q11EdgeS002G000082P07LogH5 q11EdgeS002G000082P07LogH4 q11EdgeS002G000082P07LogH5_exact hBridge32
theorem q11EdgeS002G000082P07LogH3_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 3 3 = q11EdgeS002G000082P07LogH3 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH3 = N3.frac (230714275982601137962983611753729582827067907965) (1602484801331969709244251356416736248962217117359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P07LogH4 = N3.frac (102628013558145196907516) (916186007695870903889337) := rfl
  have hInt19 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (916186007695870903889337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228926400190281387034893050916676606994602445337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2488704775811956092769 : Int) * (102628013558145196907516 : Int) * (228926400190281387034893050916676606994602445337 : Int) = (255410827474250132584365833864710833209351804 : Int) * 249868911189782973788001 * 916186007695870903889337 := rfl
  have hBridge23 : ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH4) = N3.frac (255410827474250132584365833864710833209351804) (228926400190281387034893050916676606994602445337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228926400190281387034893050916676606994602445337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1602484801331969709244251356416736248962217117359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228926400190281387034893050916676606994602445337 + (255410827474250132584365833864710833209351804 : Int) * 7) * (1602484801331969709244251356416736248962217117359 : Int) = (230714275982601137962983611753729582827067907965 : Int) * 7 * 228926400190281387034893050916676606994602445337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH4)) = N3.frac (230714275982601137962983611753729582827067907965) (1602484801331969709244251356416736248962217117359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1602484801331969709244251356416736248962217117359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1602484801331969709244251356416736248962217117359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230714275982601137962983611753729582827067907965 : Int) * 1602484801331969709244251356416736248962217117359 = (230714275982601137962983611753729582827067907965 : Int) * 1602484801331969709244251356416736248962217117359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH4)) = q11EdgeS002G000082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 3 2 q11EdgeS002G000082P07LogH4 q11EdgeS002G000082P07LogH3 q11EdgeS002G000082P07LogH4_exact hBridge32
theorem q11EdgeS002G000082P07LogH2_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 2 4 = q11EdgeS002G000082P07LogH2 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH2 = N3.frac (57611718729917776776558825709850866895230330834485998347650205781862112) (286007951790710679843359226242025583669031583323367740122397842145006685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P07LogH3 = N3.frac (230714275982601137962983611753729582827067907965) (1602484801331969709244251356416736248962217117359) := rfl
  have hInt19 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1602484801331969709244251356416736248962217117359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57201590358142135968671845248405116733806316664673548024479568429001337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2488704775811956092769 : Int) * (230714275982601137962983611753729582827067907965 : Int) * (57201590358142135968671845248405116733806316664673548024479568429001337 : Int) = (82025674355128161577396092289150032284802833962490064634127470572155 : Int) * 249868911189782973788001 * 1602484801331969709244251356416736248962217117359 := rfl
  have hBridge23 : ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH3) = N3.frac (82025674355128161577396092289150032284802833962490064634127470572155) (57201590358142135968671845248405116733806316664673548024479568429001337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57201590358142135968671845248405116733806316664673548024479568429001337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286007951790710679843359226242025583669031583323367740122397842145006685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57201590358142135968671845248405116733806316664673548024479568429001337 + (82025674355128161577396092289150032284802833962490064634127470572155 : Int) * 5) * (286007951790710679843359226242025583669031583323367740122397842145006685 : Int) = (57611718729917776776558825709850866895230330834485998347650205781862112 : Int) * 5 * 57201590358142135968671845248405116733806316664673548024479568429001337 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH3)) = N3.frac (57611718729917776776558825709850866895230330834485998347650205781862112) (286007951790710679843359226242025583669031583323367740122397842145006685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286007951790710679843359226242025583669031583323367740122397842145006685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286007951790710679843359226242025583669031583323367740122397842145006685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57611718729917776776558825709850866895230330834485998347650205781862112 : Int) * 286007951790710679843359226242025583669031583323367740122397842145006685 = (57611718729917776776558825709850866895230330834485998347650205781862112 : Int) * 286007951790710679843359226242025583669031583323367740122397842145006685 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH3)) = q11EdgeS002G000082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 2 3 q11EdgeS002G000082P07LogH3 q11EdgeS002G000082P07LogH2 q11EdgeS002G000082P07LogH3_exact hBridge32
theorem q11EdgeS002G000082P07LogH1_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 1 5 = q11EdgeS002G000082P07LogH1 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH1 = N3.frac (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023) (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P07LogH2 = N3.frac (57611718729917776776558825709850866895230330834485998347650205781862112) (286007951790710679843359226242025583669031583323367740122397842145006685) := rfl
  have hInt19 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286007951790710679843359226242025583669031583323367740122397842145006685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2488704775811956092769 : Int) * (57611718729917776776558825709850866895230330834485998347650205781862112 : Int) * (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) = (143378559545881492458856710828628448652702521830553748265107651617849097724964373188638268128 : Int) * 249868911189782973788001 * 286007951790710679843359226242025583669031583323367740122397842145006685 := rfl
  have hBridge23 : ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH2) = N3.frac (143378559545881492458856710828628448652702521830553748265107651617849097724964373188638268128) (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 + (143378559545881492458856710828628448652702521830553748265107651617849097724964373188638268128 : Int) * 3) * (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) = (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023 : Int) * 3 * 71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH2)) = N3.frac (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023) (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023 : Int) * 71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 = (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023 : Int) * 71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH2)) = q11EdgeS002G000082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 1 4 q11EdgeS002G000082P07LogH2 q11EdgeS002G000082P07LogH1 q11EdgeS002G000082P07LogH2_exact hBridge32
theorem q11EdgeS002G000082P07LogH0_exact : hsum (q11EdgeS002G000082P07LogY ^ 2) 0 6 = q11EdgeS002G000082P07LogH0 := by
  have hBridge1 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt2 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge6 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge8 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P07LogH0 = N3.frac (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372) (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P07LogH1 = N3.frac (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023) (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685) := rfl
  have hInt19 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2488704775811956092769 : Int) * (23964877061400820527920896399313045020638853387939594397498795087831140239032871970615944197023 : Int) * (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) = (59641503994454618179219200432911940774148148827739910349722170646215667432476492662166783442878620313333534201626687 : Int) * 249868911189782973788001 * 71464495505564817106386119065453249715958452598327121947701062308639873423923722792281917786685 := rfl
  have hBridge23 : ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH1) = N3.frac (59641503994454618179219200432911940774148148827739910349722170646215667432476492662166783442878620313333534201626687) (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 + (59641503994454618179219200432911940774148148827739910349722170646215667432476492662166783442878620313333534201626687 : Int) * 1) * (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) = (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372 : Int) * 1 * 17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH1)) = N3.frac (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372) (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372 : Int) * 17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 = (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372 : Int) * 17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P07LogY ^ 2) * q11EdgeS002G000082P07LogH1)) = q11EdgeS002G000082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 0 5 q11EdgeS002G000082P07LogH1 q11EdgeS002G000082P07LogH0 q11EdgeS002G000082P07LogH1_exact hBridge32
theorem q11EdgeS002G000082P07LogP0_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P07LogP0 := by
  have hBridge1 : q11EdgeS002G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P07LogP1_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P07LogP1 := by
  have hBridge1 : q11EdgeS002G000082P07LogP1 = N3.frac (2488704775811956092769) (249868911189782973788001) := rfl
  have hBridge2 : q11EdgeS002G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt4 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge8 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge10 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2488704775811956092769 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 1 * 249868911189782973788001 := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogP0 * (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2488704775811956092769 : Int) * 249868911189782973788001 = (2488704775811956092769 : Int) * 249868911189782973788001 := rfl
  have hBridge19 : (q11EdgeS002G000082P07LogP0 * (q11EdgeS002G000082P07LogY ^ 2)) = q11EdgeS002G000082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 0 q11EdgeS002G000082P07LogP0 q11EdgeS002G000082P07LogP1 q11EdgeS002G000082P07LogP0_exact hBridge19
theorem q11EdgeS002G000082P07LogP2_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P07LogP2 := by
  have hBridge1 : q11EdgeS002G000082P07LogP2 = N3.frac (6193651461149238635988379240534700934087361) (62434472779167651009516286613639074634891576001) := rfl
  have hBridge2 : q11EdgeS002G000082P07LogP1 = N3.frac (2488704775811956092769) (249868911189782973788001) := rfl
  have hBridge3 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt4 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge8 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge10 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge9.trans hBridge8
  have hInt11 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62434472779167651009516286613639074634891576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2488704775811956092769 : Int) * (2488704775811956092769 : Int) * (62434472779167651009516286613639074634891576001 : Int) = (6193651461149238635988379240534700934087361 : Int) * 249868911189782973788001 * 249868911189782973788001 := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogP1 * (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (6193651461149238635988379240534700934087361) (62434472779167651009516286613639074634891576001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62434472779167651009516286613639074634891576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62434472779167651009516286613639074634891576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6193651461149238635988379240534700934087361 : Int) * 62434472779167651009516286613639074634891576001 = (6193651461149238635988379240534700934087361 : Int) * 62434472779167651009516286613639074634891576001 := rfl
  have hBridge19 : (q11EdgeS002G000082P07LogP1 * (q11EdgeS002G000082P07LogY ^ 2)) = q11EdgeS002G000082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 1 q11EdgeS002G000082P07LogP1 q11EdgeS002G000082P07LogP2 q11EdgeS002G000082P07LogP1_exact hBridge19
theorem q11EdgeS002G000082P07LogP3_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P07LogP3 := by
  have hBridge1 : q11EdgeS002G000082P07LogP3 = N3.frac (15414169971076810221366509865705883244493722984650283242466392609) (15600433734038764355092321431383213654674449999456422188494427753364001) := rfl
  have hBridge2 : q11EdgeS002G000082P07LogP2 = N3.frac (6193651461149238635988379240534700934087361) (62434472779167651009516286613639074634891576001) := rfl
  have hBridge3 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt4 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge8 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge10 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge9.trans hBridge8
  have hInt11 : (62434472779167651009516286613639074634891576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15600433734038764355092321431383213654674449999456422188494427753364001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6193651461149238635988379240534700934087361 : Int) * (2488704775811956092769 : Int) * (15600433734038764355092321431383213654674449999456422188494427753364001 : Int) = (15414169971076810221366509865705883244493722984650283242466392609 : Int) * 62434472779167651009516286613639074634891576001 * 249868911189782973788001 := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogP2 * (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (15414169971076810221366509865705883244493722984650283242466392609) (15600433734038764355092321431383213654674449999456422188494427753364001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15600433734038764355092321431383213654674449999456422188494427753364001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15600433734038764355092321431383213654674449999456422188494427753364001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15414169971076810221366509865705883244493722984650283242466392609 : Int) * 15600433734038764355092321431383213654674449999456422188494427753364001 = (15414169971076810221366509865705883244493722984650283242466392609 : Int) * 15600433734038764355092321431383213654674449999456422188494427753364001 := rfl
  have hBridge19 : (q11EdgeS002G000082P07LogP2 * (q11EdgeS002G000082P07LogY ^ 2)) = q11EdgeS002G000082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 2 q11EdgeS002G000082P07LogP2 q11EdgeS002G000082P07LogP3 q11EdgeS002G000082P07LogP2_exact hBridge19
theorem q11EdgeS002G000082P07LogP4_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P07LogP4 := by
  have hBridge1 : q11EdgeS002G000082P07LogP4 = N3.frac (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321) (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001) := rfl
  have hBridge2 : q11EdgeS002G000082P07LogP3 = N3.frac (15414169971076810221366509865705883244493722984650283242466392609) (15600433734038764355092321431383213654674449999456422188494427753364001) := rfl
  have hBridge3 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt4 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge8 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge10 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge9.trans hBridge8
  have hInt11 : (15600433734038764355092321431383213654674449999456422188494427753364001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15414169971076810221366509865705883244493722984650283242466392609 : Int) * (2488704775811956092769 : Int) * (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 : Int) = (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321 : Int) * 15600433734038764355092321431383213654674449999456422188494427753364001 * 249868911189782973788001 := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogP3 * (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321) (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321 : Int) * 3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 = (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321 : Int) * 3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 := rfl
  have hBridge19 : (q11EdgeS002G000082P07LogP3 * (q11EdgeS002G000082P07LogY ^ 2)) = q11EdgeS002G000082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 3 q11EdgeS002G000082P07LogP3 q11EdgeS002G000082P07LogP4 q11EdgeS002G000082P07LogP3_exact hBridge19
theorem q11EdgeS002G000082P07LogP5_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P07LogP5 := by
  have hBridge1 : q11EdgeS002G000082P07LogP5 = N3.frac (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849) (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001) := rfl
  have hBridge2 : q11EdgeS002G000082P07LogP4 = N3.frac (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321) (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001) := rfl
  have hBridge3 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt4 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge8 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge10 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge9.trans hBridge8
  have hInt11 : (3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38361318422196098712676416694791313686632860716761639658791487006485176372597979944321 : Int) * (2488704775811956092769 : Int) * (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 : Int) = (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849 : Int) * 3898063391212626387621061039933813620870461050817843015329148853198538550395839425033559152001 * 249868911189782973788001 := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogP4 * (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849) (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849 : Int) * 974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 = (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849 : Int) * 974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 := rfl
  have hBridge19 : (q11EdgeS002G000082P07LogP4 * (q11EdgeS002G000082P07LogY ^ 2)) = q11EdgeS002G000082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 4 q11EdgeS002G000082P07LogP4 q11EdgeS002G000082P07LogP5 q11EdgeS002G000082P07LogP4_exact hBridge19
theorem q11EdgeS002G000082P07LogP6_exact : (q11EdgeS002G000082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P07LogP6 := by
  have hBridge1 : q11EdgeS002G000082P07LogP6 = N3.frac (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881) (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001) := rfl
  have hBridge2 : q11EdgeS002G000082P07LogP5 = N3.frac (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849) (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001) := rfl
  have hBridge3 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hInt4 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge8 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge10 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge9.trans hBridge8
  have hInt11 : (974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95469996363762603072162955493276634070560530392553665607046514166444364535466907814198399145988103330714849 : Int) * (2488704775811956092769 : Int) * (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 : Int) = (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881 : Int) * 974004855311051987323210564032705689168763567561346106773709237907579251220870846882535872928524684314978324308940001 * 249868911189782973788001 := rfl
  have hBridge15 : (q11EdgeS002G000082P07LogP5 * (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881) (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881 : Int) * 243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 = (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881 : Int) * 243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 := rfl
  have hBridge19 : (q11EdgeS002G000082P07LogP5 * (q11EdgeS002G000082P07LogY ^ 2)) = q11EdgeS002G000082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07LogY ^ 2) 5 q11EdgeS002G000082P07LogP5 q11EdgeS002G000082P07LogP6 q11EdgeS002G000082P07LogP5_exact hBridge19
def q11EdgeS002G000082P07LogPositive : QI := ⟨((270963920485 : Rat) / 549755813888), ((541927840973 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P07LogPositive_exact : logPos q11EdgeS002G000082P07LogArgument q11EdgeS002G000082P07LogK = q11EdgeS002G000082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P07LogArgument q11EdgeS002G000082P07LogK q11EdgeS002G000082P07LogDown q11EdgeS002G000082P07LogUp q11EdgeS002G000082P07LogY q11EdgeS002G000082P07LogH0 q11EdgeS002G000082P07LogP6 q11EdgeS002G000082P07LogPositive
    q11EdgeS002G000082P07LogDown_exact q11EdgeS002G000082P07LogUp_exact q11EdgeS002G000082P07LogY_exact q11EdgeS002G000082P07LogH0_exact q11EdgeS002G000082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07LogDown = N3.frac (224990987057) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G000082P07LogUp = N3.frac (899963948229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P07LogY = N3.frac (-49886919887) (499868894001) := rfl
  have hBridge7 : q11EdgeS002G000082P07LogH0 = N3.frac (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372) (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685) := rfl
  have hBridge8 : q11EdgeS002G000082P07LogP6 = N3.frac (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881) (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (224990987057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224990987056 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (499868894001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499868894000 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49886919887 : Int) * 1 < (0 : Int) * 499868894001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49886919886 rfl
  have hBridge16 : q11EdgeS002G000082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082P07LogY) = N3.frac (49886919887) (499868894001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49886919887) (499868894001))
  have hInt18 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49886919887 : Int) * (17916397184697074385771412874365849575534813554119085201201058198951835273148442018841991120465831166087936146532193372 : Int) * (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) = (-893793871016655292246258206758289533703398198953820542290044466550734713643177089252834955538244285503496661739223023615356388964 : Int) * 499868894001 * 17856755680702619767592193673932937634760665405291345290851336028305619605715965526179824337022952545774602612330566685 := rfl
  have hBridge22 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0) = N3.frac (-893793871016655292246258206758289533703398198953820542290044466550734713643177089252834955538244285503496661739223023615356388964) (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-893793871016655292246258206758289533703398198953820542290044466550734713643177089252834955538244285503496661739223023615356388964 : Int) * (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) = (-1787587742033310584492516413516579067406796397907641084580088933101469427286354178505669911076488571006993323478446047230712777928 : Int) * 1 * 8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) = N3.frac (-1787587742033310584492516413516579067406796397907641084580088933101469427286354178505669911076488571006993323478446047230712777928) (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121654858614933832868257194945720495203792332786720295864058693407169461993074312253333808906033894168817807586546112854968459270386685150813014703622001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49886919887 : Int) * (237596635897246072456312937724184108699315819763657044147256081551581298947884723489317190943891361244694655671868238821729826881 : Int) * (121654858614933832868257194945720495203792332786720295864058693407169461993074312253333808906033894168817807586546112854968459270386685150813014703622001 : Int) = (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * 499868894001 * 243373532690134664261719514560269428745914450435826441750189934734005017040208761692408089998777731664213196380413100197004949402172002728001 := rfl
  have hBridge32 : ((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) = N3.frac (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447) (121654858614933832868257194945720495203792332786720295864058693407169461993074312253333808906033894168817807586546112854968459270386685150813014703622001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (499868894001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49886919887 : Int) * (-49886919887 : Int) * (249868911189782973788001 : Int) = (2488704775811956092769 : Int) * 499868894001 * 499868894001 := rfl
  have hBridge37 : (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) = N3.frac (2488704775811956092769) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082P07LogY ^ 2) = (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogY) := pow_two q11EdgeS002G000082P07LogY
  have hBridge39 : (q11EdgeS002G000082P07LogY ^ 2) = N3.frac (2488704775811956092769) (249868911189782973788001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 249868911189782973788001 - (2488704775811956092769 : Int) * 1) * (249868911189782973788001 : Int) = (247380206413971017695232 : Int) * 1 * 249868911189782973788001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2)) = N3.frac (247380206413971017695232) (249868911189782973788001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (121654858614933832868257194945720495203792332786720295864058693407169461993074312253333808906033894168817807586546112854968459270386685150813014703622001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (249868911189782973788001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (120443171149718296432892569307006814160003435524339721432395045978616539500714495955816435381201364725612211316748015593287898936876033573642220425183232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247380206413971017695232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * 249868911189782973788001 * (120443171149718296432892569307006814160003435524339721432395045978616539500714495955816435381201364725612211316748015593287898936876033573642220425183232 : Int) = (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * 121654858614933832868257194945720495203792332786720295864058693407169461993074312253333808906033894168817807586546112854968459270386685150813014703622001 * (247380206413971017695232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))) = N3.frac (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447) (120443171149718296432892569307006814160003435524339721432395045978616539500714495955816435381201364725612211316748015593287898936876033573642220425183232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (120443171149718296432892569307006814160003435524339721432395045978616539500714495955816435381201364725612211316748015593287898936876033573642220425183232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * (60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 : Int) = (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * 1 * 120443171149718296432892569307006814160003435524339721432395045978616539500714495955816435381201364725612211316748015593287898936876033573642220425183232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2)))) = N3.frac (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447) (60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G000082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G000082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G000082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899963948229 : Int) * 274877906944 - (224990987057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G000082P07LogUp - q11EdgeS002G000082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899963948228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (224990987057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (899963948228 : Int) = (1 : Int) * 1099511627776 * (224990987057 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082P07LogUp - q11EdgeS002G000082P07LogDown) / q11EdgeS002G000082P07LogDown) = N3.frac (1) (899963948228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1787587742033310584492516413516579067406796397907641084580088933101469427286354178505669911076488571006993323478446047230712777928 : Int) * 60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 - (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * 8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685) * (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) = (-663320736911579035102909285438900261917140338817889034077890194363487385139485504841283594451547838316036855387114993471123964580868714738238723635193529 : Int) * 8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 * 60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) = N3.frac (-663320736911579035102909285438900261917140338817889034077890194363487385139485504841283594451547838316036855387114993471123964580868714738238723635193529) (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-663320736911579035102909285438900261917140338817889034077890194363487385139485504841283594451547838316036855387114993471123964580868714738238723635193529 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880) * (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 : Int) = (155688522991360761331764687651904398329994998423430258160889039314766817643616544015138861956347810062546550286227060045499780523235084767745458557017048876981478584471 : Int) * 3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogK : Rat) * L2.lo)) = N3.frac (155688522991360761331764687651904398329994998423430258160889039314766817643616544015138861956347810062546550286227060045499780523235084767745458557017048876981478584471) (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1787587742033310584492516413516579067406796397907641084580088933101469427286354178505669911076488571006993323478446047230712777928 : Int) * 60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 + (11852964340426623180553480831647992733121268072261290235517386371237274918780522588822713804949790250445458891279540989719419148370826082447 : Int) * 8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685) * (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) = (-663320736910275209025462356889039379025659059617245694589941452437580472638649404600217736966777339797492378459565992993083215071999578631917932766124359 : Int) * 8926036712558892441809549514590246359332722708481807183715257004182334102322261385319352801988126366007857933660965733836526956685 * 60221585574859148216446284653503407080001717762169860716197522989308269750357247977908217690600682362806105658374007796643949468438016786821110212591616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) = N3.frac (-663320736910275209025462356889039379025659059617245694589941452437580472638649404600217736966777339797492378459565992993083215071999578631917932766124359) (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899963948228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-663320736910275209025462356889039379025659059617245694589941452437580472638649404600217736966777339797492378459565992993083215071999578631917932766124359 : Int) * 899963948228 + (1 : Int) * 3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880) * (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) = (-663320736906594853592182120519930233595995912453669652182047125685737122948166390821937452457717153416651581673423361706290768475653544338556222343043399 : Int) * 3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 * 899963948228 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogUp - q11EdgeS002G000082P07LogDown) / q11EdgeS002G000082P07LogDown)) = N3.frac (-663320736906594853592182120519930233595995912453669652182047125685737122948166390821937452457717153416651581673423361706290768475653544338556222343043399) (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-663320736906594853592182120519930233595995912453669652182047125685737122948166390821937452457717153416651581673423361706290768475653544338556222343043399 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880) * (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 : Int) = (155688522991836089921589302379457506685807926815855992612683011631000414877456530604929024694203753126108011323545735019444209149908377006791356852697497497136351580009 : Int) * 3312187206617253151904545655942687389400094476919342339390863764411954836269648638784951972983037529954335811210570428815417220764090923275161061692538880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogUp - q11EdgeS002G000082P07LogDown) / q11EdgeS002G000082P07LogDown)) + ((q11EdgeS002G000082P07LogK : Rat) * L2.hi)) = N3.frac (155688522991836089921589302379457506685807926815855992612683011631000414877456530604929024694203753126108011323545735019444209149908377006791356852697497497136351580009) (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541927840970 : Int) * 315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 ≤ (155688522991360761331764687651904398329994998423430258160889039314766817643616544015138861956347810062546550286227060045499780523235084767745458557017048876981478584471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155456123410369601804426319362411807426154980186373154271300486571716119447134256682287424702763062207681656435135193496609038979814680033400238353658295814993525866496 rfl
  have hInt115 : (155688522991360761331764687651904398329994998423430258160889039314766817643616544015138861956347810062546550286227060045499780523235084767745458557017048876981478584471 : Int) * 1099511627776 < ((541927840970 : Int)+1) * 315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160418663597653960808540757505901732975312770069148843122389981683513338052336324256524065640620491292907314818314287400857355517493185421765725934341704185006474133503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogK : Rat) * L2.lo))) = N3.frac (541927840970) 1099511627776 := root129_rdn_cert (541927840970 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541927840973 : Int)-1) * 315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 < (155688522991836089921589302379457506685807926815855992612683011631000414877456530604929024694203753126108011323545735019444209149908377006791356852697497497136351580009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46335860920855246022473091414164615124565675959642664291003074100631770906386108976593178028034212169561516973349338381480011483502289382822521662075824357525090729983 rfl
  have hInt119 : (155688522991836089921589302379457506685807926815855992612683011631000414877456530604929024694203753126108011323545735019444209149908377006791356852697497497136351580009 : Int) * 1099511627776 ≤ (541927840973 : Int) * 315874787008023562612967076868313540401467750255521997393690468255229457499470580938811490343383553500588971253449480897466394497307865455165964288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269538926087168316590493985454148925276902074295879333102687394154597686593084471962218312315349341331027454280100142515986383013805576072343442625924175642474909270016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogUp - q11EdgeS002G000082P07LogDown) / q11EdgeS002G000082P07LogDown)) + ((q11EdgeS002G000082P07LogK : Rat) * L2.hi))) = N3.frac (541927840973) 1099511627776 := root129_rup_cert (541927840973 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082P07LogPositive.lo = N3.frac (270963920485) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G000082P07LogPositive.hi = N3.frac (541927840973) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541927840970 : Int) * 549755813888 = (270963920485 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogK : Rat) * L2.lo))) = q11EdgeS002G000082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541927840973 : Int) * 1099511627776 = (541927840973 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082P07LogY * q11EdgeS002G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P07LogY) * q11EdgeS002G000082P07LogP6) / ((1 : Rat) - (q11EdgeS002G000082P07LogY ^ 2))))) + ((q11EdgeS002G000082P07LogUp - q11EdgeS002G000082P07LogDown) / q11EdgeS002G000082P07LogDown)) + ((q11EdgeS002G000082P07LogK : Rat) * L2.hi))) = q11EdgeS002G000082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082P07LogValue : QI := ⟨((270963920485 : Rat) / 549755813888), ((541927840973 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P07LogValue_exact : logI q11EdgeS002G000082P07LogArgument = q11EdgeS002G000082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P07LogArgument q11EdgeS002G000082P07LogK q11EdgeS002G000082P07LogPositive q11EdgeS002G000082P07LogValue q11EdgeS002G000082P07LogK_exact q11EdgeS002G000082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07LogArgument = N3.frac (157314472335713127117495445783953223049) (96097789189772722667357395774125390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96097789189772722667357395774125390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96097789189772722667357395774125390624 rfl
  have hInt7 : (0 : Int) * 96097789189772722667357395774125390625 < (157314472335713127117495445783953223049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157314472335713127117495445783953223048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P07LogPositive.lo = N3.frac (270963920485) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G000082P07LogPositive.hi = N3.frac (541927840973) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P07LogValue.lo = N3.frac (270963920485) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G000082P07LogValue.hi = N3.frac (541927840973) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270963920485 : Int) * 549755813888 = (270963920485 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G000082P07LogPositive.lo = q11EdgeS002G000082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541927840973 : Int) * 1099511627776 = (541927840973 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P07LogPositive.hi = q11EdgeS002G000082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P07AtanMagnitude : Rat := ((12466077604973069507 : Rat) / 1382527208593750000)
def q11EdgeS002G000082P07AtanReduced : Rat := ((1382527208593750000 : Rat) / 12466077604973069507)
def q11EdgeS002G000082P07AtanRatio : Rat := ((1382527208593750000 : Rat) / 12466077604973069507)
def q11EdgeS002G000082P07AtanDown : Rat := ((121939297165 : Rat) / 1099511627776)
def q11EdgeS002G000082P07AtanUp : Rat := ((60969648583 : Rat) / 549755813888)
def q11EdgeS002G000082P07AtanIndex : Nat := 0
theorem q11EdgeS002G000082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P07AtanArgument = q11EdgeS002G000082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P07AtanArgument = N3.frac (12466077604973069507) (1382527208593750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1382527208593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382527208593749999 rfl
  have hInt5 : (0 : Int) * 1382527208593750000 ≤ (12466077604973069507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12466077604973069507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P07AtanMagnitude = N3.frac (12466077604973069507) (1382527208593750000) := rfl
  have hInt8 : (1382527208593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1382527208593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12466077604973069507 : Int) * 1382527208593750000 = (12466077604973069507 : Int) * 1382527208593750000 := rfl
  have hBridge11 : q11EdgeS002G000082P07AtanArgument = q11EdgeS002G000082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P07AtanMagnitude = q11EdgeS002G000082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P07AtanMagnitude = N3.frac (12466077604973069507) (1382527208593750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1382527208593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382527208593749999 rfl
  have hInt5 : (1 : Int) * 1382527208593750000 < (12466077604973069507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11083550396379319506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1382527208593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1382527208593750000 * (12466077604973069507 : Int) = (1382527208593750000 : Int) * 1 * (12466077604973069507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P07AtanMagnitude) = N3.frac (1382527208593750000) (12466077604973069507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P07AtanReduced = N3.frac (1382527208593750000) (12466077604973069507) := rfl
  have hInt14 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1382527208593750000 : Int) * 12466077604973069507 = (1382527208593750000 : Int) * 12466077604973069507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P07AtanMagnitude) = q11EdgeS002G000082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P07AtanIndex_exact : atIdx q11EdgeS002G000082P07AtanReduced = q11EdgeS002G000082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P07AtanReduced = N3.frac (1382527208593750000) (12466077604973069507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12466077604973069507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12466077604973069506 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1382527208593750000 : Int) * 8 < (1 : Int) * 12466077604973069507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405859936223069506 rfl
  have hBridge13 : q11EdgeS002G000082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P07AtanIndex]
theorem q11EdgeS002G000082P07AtanRatio_exact : (q11EdgeS002G000082P07AtanReduced - (q11EdgeS002G000082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P07AtanReduced * ((q11EdgeS002G000082P07AtanIndex : Rat) / 4)) = q11EdgeS002G000082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P07AtanReduced = N3.frac (1382527208593750000) (12466077604973069507) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1382527208593750000 : Int) * 1 - (0 : Int) * 12466077604973069507) * (12466077604973069507 : Int) = (1382527208593750000 : Int) * 12466077604973069507 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P07AtanReduced - ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1382527208593750000) (12466077604973069507) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1382527208593750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12466077604973069507 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P07AtanReduced * ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P07AtanReduced * ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1382527208593750000 : Int) * 1 * (12466077604973069507 : Int) = (1382527208593750000 : Int) * 12466077604973069507 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P07AtanReduced - ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P07AtanReduced * ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1382527208593750000) (12466077604973069507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P07AtanRatio = N3.frac (1382527208593750000) (12466077604973069507) := rfl
  have hInt35 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12466077604973069507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1382527208593750000 : Int) * 12466077604973069507 = (1382527208593750000 : Int) * 12466077604973069507 := rfl
  have hBridge38 : ((q11EdgeS002G000082P07AtanReduced - ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P07AtanReduced * ((q11EdgeS002G000082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P07AtanDown_exact : rdn q11EdgeS002G000082P07AtanRatio = q11EdgeS002G000082P07AtanDown := by
  have hBridge1 : q11EdgeS002G000082P07AtanRatio = N3.frac (1382527208593750000) (12466077604973069507) := rfl
  have hInt2 : 0 < (12466077604973069507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121939297165 : Int) * 12466077604973069507 ≤ (1382527208593750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10760953963726952345 rfl
  have hInt4 : (1382527208593750000 : Int) * 1099511627776 < ((121939297165 : Int)+1) * 12466077604973069507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705123641246117161 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P07AtanRatio) = N3.frac (121939297165) 1099511627776 := root129_rdn_cert (121939297165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121939297165 : Int) * 1099511627776 = (121939297165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P07AtanRatio) = q11EdgeS002G000082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P07AtanUp_exact : rup q11EdgeS002G000082P07AtanRatio = q11EdgeS002G000082P07AtanUp := by
  have hBridge1 : q11EdgeS002G000082P07AtanRatio = N3.frac (1382527208593750000) (12466077604973069507) := rfl
  have hInt2 : 0 < (12466077604973069507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121939297166 : Int)-1) * 12466077604973069507 < (1382527208593750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10760953963726952344 rfl
  have hInt4 : (1382527208593750000 : Int) * 1099511627776 ≤ (121939297166 : Int) * 12466077604973069507 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705123641246117162 rfl
  have hBridge5 : (rup q11EdgeS002G000082P07AtanRatio) = N3.frac (121939297166) 1099511627776 := root129_rup_cert (121939297166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P07AtanUp = N3.frac (60969648583) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121939297166 : Int) * 549755813888 = (60969648583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P07AtanRatio) = q11EdgeS002G000082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P07AtanH0 : Rat := ((254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS002G000082P07AtanH1 : Rat := ((69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953 : Rat) / (99 * 2 ^ 320))
def q11EdgeS002G000082P07AtanH2 : Rat := ((173395695342104541380701166960945022044526055143841348756046205179818648699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G000082P07AtanH3 : Rat := ((143318458169330950384693650275810347068566186970799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G000082P07AtanH4 : Rat := ((13164361286023073328432911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P07AtanP1 : Rat := ((14869192193094177037225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082P07AtanP2 : Rat := ((221092876475172822182340550083190479035700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082P07AtanP3 : Rat := ((3287472472833374957977420007427275963132381508126131384864580765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082P07AtanP4 : Rat := ((48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082P07AtanP5 : Rat := ((726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082P07AtanP6 : Rat := ((10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082P07AtanH6_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 6 0 = q11EdgeS002G000082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P07AtanH5_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 5 1 = q11EdgeS002G000082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14869192193094177037225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH6)) = q11EdgeS002G000082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P07AtanDown ^ 2) 5 0 q11EdgeS002G000082P07AtanH6 q11EdgeS002G000082P07AtanH5 q11EdgeS002G000082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_09eb21a6478fd548 : q11EdgeS002G000082P07AtanH4 = N3.frac (13164361286023073328432911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanH4_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 4 2 = q11EdgeS002G000082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH4 = N3.frac (13164361286023073328432911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09eb21a6478fd548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14869192193094177037225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14869192193094177037225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH5) = N3.frac (-14869192193094177037225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14869192193094177037225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164361286023073328432911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH5)) = N3.frac (13164361286023073328432911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164361286023073328432911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164361286023073328432911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH5)) = q11EdgeS002G000082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P07AtanDown ^ 2) 4 1 q11EdgeS002G000082P07AtanH5 q11EdgeS002G000082P07AtanH4 q11EdgeS002G000082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a9934369e4e3806 : q11EdgeS002G000082P07AtanH3 = N3.frac (143318458169330950384693650275810347068566186970799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanH3_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 3 3 = q11EdgeS002G000082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH3 = N3.frac (143318458169330950384693650275810347068566186970799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a9934369e4e3806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P07AtanH4 = N3.frac (13164361286023073328432911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09eb21a6478fd548
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14869192193094177037225 : Int) * (13164361286023073328432911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-195743418061205502495878309014524553910162111975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH4) = N3.frac (-195743418061205502495878309014524553910162111975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-195743418061205502495878309014524553910162111975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143318458169330950384693650275810347068566186970799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH4)) = N3.frac (143318458169330950384693650275810347068566186970799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143318458169330950384693650275810347068566186970799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143318458169330950384693650275810347068566186970799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH4)) = q11EdgeS002G000082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P07AtanDown ^ 2) 3 2 q11EdgeS002G000082P07AtanH4 q11EdgeS002G000082P07AtanH3 q11EdgeS002G000082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_43b8446a09245e3c : q11EdgeS002G000082P07AtanH2 = N3.frac (173395695342104541380701166960945022044526055143841348756046205179818648699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanH2_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 2 4 = q11EdgeS002G000082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH2 = N3.frac (173395695342104541380701166960945022044526055143841348756046205179818648699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43b8446a09245e3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P07AtanH3 = N3.frac (143318458169330950384693650275810347068566186970799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a9934369e4e3806
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14869192193094177037225 : Int) * (143318458169330950384693650275810347068566186970799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-304432814191101449609057122520782204478970129368985619598561749630141825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH3) = N3.frac (-304432814191101449609057122520782204478970129368985619598561749630141825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-304432814191101449609057122520782204478970129368985619598561749630141825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173395695342104541380701166960945022044526055143841348756046205179818648699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH3)) = N3.frac (173395695342104541380701166960945022044526055143841348756046205179818648699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173395695342104541380701166960945022044526055143841348756046205179818648699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173395695342104541380701166960945022044526055143841348756046205179818648699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH3)) = q11EdgeS002G000082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P07AtanDown ^ 2) 2 3 q11EdgeS002G000082P07AtanH3 q11EdgeS002G000082P07AtanH2 q11EdgeS002G000082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_054a6a4f3eb26f97 : q11EdgeS002G000082P07AtanH1 = N3.frac (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanH1_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 1 5 = q11EdgeS002G000082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH1 = N3.frac (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_054a6a4f3eb26f97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P07AtanH2 = N3.frac (173395695342104541380701166960945022044526055143841348756046205179818648699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43b8446a09245e3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14869192193094177037225 : Int) * (173395695342104541380701166960945022044526055143841348756046205179818648699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-515650783899391440748531074229025020876832315398431810171351289007665596660004035120854984164055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH2) = N3.frac (-515650783899391440748531074229025020876832315398431810171351289007665596660004035120854984164055) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-515650783899391440748531074229025020876832315398431810171351289007665596660004035120854984164055 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH2)) = N3.frac (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH2)) = q11EdgeS002G000082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P07AtanDown ^ 2) 1 4 q11EdgeS002G000082P07AtanH2 q11EdgeS002G000082P07AtanH1 q11EdgeS002G000082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48dc9ae109a618cc : q11EdgeS002G000082P07AtanH0 = N3.frac (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanH0_exact : hsum (-q11EdgeS002G000082P07AtanDown ^ 2) 0 6 = q11EdgeS002G000082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge8 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (-14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P07AtanH0 = N3.frac (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48dc9ae109a618cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P07AtanH1 = N3.frac (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_054a6a4f3eb26f97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14869192193094177037225 : Int) * (69971921401490641278287185229366194761012416922371109598081021769125585354101134115636893884742953 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-1040425947438844010104204313318591111306149820765346056251719060594828233359472699532267159087812411769332740944237425425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH1) = N3.frac (-1040425947438844010104204313318591111306149820765346056251719060594828233359472699532267159087812411769332740944237425425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-1040425947438844010104204313318591111306149820765346056251719060594828233359472699532267159087812411769332740944237425425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH1)) = N3.frac (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P07AtanDown ^ 2)) * q11EdgeS002G000082P07AtanH1)) = q11EdgeS002G000082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P07AtanDown ^ 2) 0 5 q11EdgeS002G000082P07AtanH1 q11EdgeS002G000082P07AtanH0 q11EdgeS002G000082P07AtanH1_exact hBridge33
theorem q11EdgeS002G000082P07AtanP0_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f97417f5a4add76b : q11EdgeS002G000082P07AtanP1 = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanP1_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP1 = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f97417f5a4add76b
  have hBridge2 : q11EdgeS002G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge10 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14869192193094177037225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07AtanP0 * (q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14869192193094177037225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14869192193094177037225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P07AtanP0 * (q11EdgeS002G000082P07AtanDown ^ 2)) = q11EdgeS002G000082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07AtanDown ^ 2) 0 q11EdgeS002G000082P07AtanP0 q11EdgeS002G000082P07AtanP1 q11EdgeS002G000082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4403b19ba6178c7 : q11EdgeS002G000082P07AtanP2 = N3.frac (221092876475172822182340550083190479035700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanP2_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP2 = N3.frac (221092876475172822182340550083190479035700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4403b19ba6178c7
  have hBridge2 : q11EdgeS002G000082P07AtanP1 = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f97417f5a4add76b
  have hBridge3 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge10 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14869192193094177037225 : Int) * (14869192193094177037225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (221092876475172822182340550083190479035700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07AtanP1 * (q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (221092876475172822182340550083190479035700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221092876475172822182340550083190479035700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (221092876475172822182340550083190479035700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P07AtanP1 * (q11EdgeS002G000082P07AtanDown ^ 2)) = q11EdgeS002G000082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07AtanDown ^ 2) 1 q11EdgeS002G000082P07AtanP1 q11EdgeS002G000082P07AtanP2 q11EdgeS002G000082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf05886eb1ab1919 : q11EdgeS002G000082P07AtanP3 = N3.frac (3287472472833374957977420007427275963132381508126131384864580765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanP3_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP3 = N3.frac (3287472472833374957977420007427275963132381508126131384864580765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf05886eb1ab1919
  have hBridge2 : q11EdgeS002G000082P07AtanP2 = N3.frac (221092876475172822182340550083190479035700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4403b19ba6178c7
  have hBridge3 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge10 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221092876475172822182340550083190479035700625 : Int) * (14869192193094177037225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3287472472833374957977420007427275963132381508126131384864580765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07AtanP2 * (q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (3287472472833374957977420007427275963132381508126131384864580765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3287472472833374957977420007427275963132381508126131384864580765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3287472472833374957977420007427275963132381508126131384864580765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P07AtanP2 * (q11EdgeS002G000082P07AtanDown ^ 2)) = q11EdgeS002G000082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07AtanDown ^ 2) 2 q11EdgeS002G000082P07AtanP2 q11EdgeS002G000082P07AtanP3 q11EdgeS002G000082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_99e3bbe03bbed153 : q11EdgeS002G000082P07AtanP4 = N3.frac (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanP4_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP4 = N3.frac (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99e3bbe03bbed153
  have hBridge2 : q11EdgeS002G000082P07AtanP3 = N3.frac (3287472472833374957977420007427275963132381508126131384864580765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf05886eb1ab1919
  have hBridge3 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge10 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3287472472833374957977420007427275963132381508126131384864580765625 : Int) * (14869192193094177037225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07AtanP3 * (q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P07AtanP3 * (q11EdgeS002G000082P07AtanDown ^ 2)) = q11EdgeS002G000082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07AtanDown ^ 2) 3 q11EdgeS002G000082P07AtanP3 q11EdgeS002G000082P07AtanP4 q11EdgeS002G000082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d62cffdaad805405 : q11EdgeS002G000082P07AtanP5 = N3.frac (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanP5_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP5 = N3.frac (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d62cffdaad805405
  have hBridge2 : q11EdgeS002G000082P07AtanP4 = N3.frac (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99e3bbe03bbed153
  have hBridge3 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge10 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48882060028066027932449748199359476061013501290986904868014398997876845189973284625390625 : Int) * (14869192193094177037225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07AtanP4 * (q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P07AtanP4 * (q11EdgeS002G000082P07AtanDown ^ 2)) = q11EdgeS002G000082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07AtanDown ^ 2) 4 q11EdgeS002G000082P07AtanP4 q11EdgeS002G000082P07AtanP5 q11EdgeS002G000082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d95337b4500484d8 : q11EdgeS002G000082P07AtanP6 = N3.frac (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanP6_exact : (q11EdgeS002G000082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P07AtanP6 = N3.frac (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d95337b4500484d8
  have hBridge2 : q11EdgeS002G000082P07AtanP5 = N3.frac (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d62cffdaad805405
  have hBridge3 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121939297165 : Int) * (121939297165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14869192193094177037225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P07AtanDown ^ 2) = (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanDown) := pow_two q11EdgeS002G000082P07AtanDown
  have hBridge10 : (q11EdgeS002G000082P07AtanDown ^ 2) = N3.frac (14869192193094177037225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726836745351680311008599586148083938768605299161692472011022256287559935840479415975846887048311558070791015625 : Int) * (14869192193094177037225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P07AtanP5 * (q11EdgeS002G000082P07AtanDown ^ 2)) = N3.frac (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P07AtanP5 * (q11EdgeS002G000082P07AtanDown ^ 2)) = q11EdgeS002G000082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P07AtanDown ^ 2) 5 q11EdgeS002G000082P07AtanP5 q11EdgeS002G000082P07AtanP6 q11EdgeS002G000082P07AtanP5_exact hBridge19
def q11EdgeS002G000082P07AtanSeries : QI := ⟨((487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Rat) / (1287 * 2 ^ 520)), ((487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G000082P07AtanShifted : QI := ⟨((487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Rat) / (1287 * 2 ^ 520)), ((487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G000082P07AtanPositive : QI := ⟨((615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401 : Rat) / (122737884521484375 * 2 ^ 520)), ((615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G000082P07AtanValue : QI := ⟨((802832901437 : Rat) / 549755813888), ((401416450719 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_84b64ea5514afa29 : q11EdgeS002G000082P07AtanSeries.lo = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bef465a06376c189 : q11EdgeS002G000082P07AtanSeries.hi = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanSeries_exact : atser q11EdgeS002G000082P07AtanRatio = q11EdgeS002G000082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P07AtanRatio q11EdgeS002G000082P07AtanDown q11EdgeS002G000082P07AtanUp q11EdgeS002G000082P07AtanH0 q11EdgeS002G000082P07AtanP6 q11EdgeS002G000082P07AtanSeries
    q11EdgeS002G000082P07AtanDown_exact q11EdgeS002G000082P07AtanUp_exact q11EdgeS002G000082P07AtanH0_exact q11EdgeS002G000082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07AtanDown = N3.frac (121939297165) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P07AtanUp = N3.frac (60969648583) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082P07AtanH0 = N3.frac (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48dc9ae109a618cc
  have hBridge7 : q11EdgeS002G000082P07AtanP6 = N3.frac (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d95337b4500484d8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121939297165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121939297165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (121939297165 : Int) * (254602311983165106365831793714979584447334723669327781713983557236929286346307805568802622815645832900385081284357764418799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (31046026979811210382401996296215874859831761161737319570211694021837706559873804603813264876748446229433990269665981301638994773404835 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanH0) = N3.frac (31046026979811210382401996296215874859831761161737319570211694021837706559873804603813264876748446229433990269665981301638994773404835) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121939297165 : Int) * (10807475259637185251104363964582277104766623643257302711413646116370815674659534447787329451082310625080321118843621650288711181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) = N3.frac (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) / (13 : Rat)) = N3.frac (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((31046026979811210382401996296215874859831761161737319570211694021837706559873804603813264876748446229433990269665981301638994773404835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanH0) - ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) / (13 : Rat))) = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((31046026979811210382401996296215874859831761161737319570211694021837706559873804603813264876748446229433990269665981301638994773404835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1317855937288284262418570181905515822970513158408867183883428831020289063885748931229293342657282206186506178904297661579382860822934464111328125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (487920466960630520664429310220294716444881083061537863847025938167998056723730051765060142440182987492010493491914972020818445980540468126021261309829917376855 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanH0) + ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) / (13 : Rat))) = N3.frac (487920466960630520664429310220294716444881083061537863847025938167998056723730051765060142440182987492010493491914972020818445980540468126021261309829917376855) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60969648583 : Int) * 1099511627776 - (121939297165 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082P07AtanUp - q11EdgeS002G000082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((487920466960630520664429310220294716444881083061537863847025938167998056723730051765060142440182987492010493491914972020818445980540468126021261309829917376855 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanH0) + ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P07AtanUp - q11EdgeS002G000082P07AtanDown)) = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P07AtanSeries.lo = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b64ea5514afa29
  have hBridge52 : q11EdgeS002G000082P07AtanSeries.hi = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bef465a06376c189
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanH0) - ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) / (13 : Rat))) = q11EdgeS002G000082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanH0) + ((q11EdgeS002G000082P07AtanDown * q11EdgeS002G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P07AtanUp - q11EdgeS002G000082P07AtanDown)) = q11EdgeS002G000082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd45345c69b12e54 : q11EdgeS002G000082P07AtanShifted.lo = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a32291e301642a27 : q11EdgeS002G000082P07AtanShifted.hi = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanShifted_exact : atanS q11EdgeS002G000082P07AtanReduced = q11EdgeS002G000082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P07AtanReduced q11EdgeS002G000082P07AtanRatio q11EdgeS002G000082P07AtanIndex q11EdgeS002G000082P07AtanSeries q11EdgeS002G000082P07AtanShifted
    q11EdgeS002G000082P07AtanIndex_exact q11EdgeS002G000082P07AtanRatio_exact q11EdgeS002G000082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07AtanSeries.lo = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b64ea5514afa29
  have hBridge5 : q11EdgeS002G000082P07AtanSeries.hi = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bef465a06376c189
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P07AtanSeries.lo) = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P07AtanSeries.hi) = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P07AtanShifted.lo = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd45345c69b12e54
  have hBridge17 : q11EdgeS002G000082P07AtanShifted.hi = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a32291e301642a27
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P07AtanSeries.lo) = q11EdgeS002G000082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P07AtanSeries.hi) = q11EdgeS002G000082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db6035f114a9ab3f : q11EdgeS002G000082P07AtanPositive.lo = N3.frac (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc6b85fb0bb5509f : q11EdgeS002G000082P07AtanPositive.hi = N3.frac (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P07AtanPositive_exact : atanP q11EdgeS002G000082P07AtanMagnitude = q11EdgeS002G000082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P07AtanMagnitude q11EdgeS002G000082P07AtanReduced q11EdgeS002G000082P07AtanShifted q11EdgeS002G000082P07AtanPositive
    q11EdgeS002G000082P07AtanReduced_exact q11EdgeS002G000082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07AtanMagnitude = N3.frac (12466077604973069507) (1382527208593750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1382527208593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382527208593749999 rfl
  have hInt7 : (1 : Int) * 1382527208593750000 < (12466077604973069507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11083550396379319506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P07AtanShifted.lo = N3.frac (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd45345c69b12e54
  have hBridge24 : q11EdgeS002G000082P07AtanShifted.hi = N3.frac (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a32291e301642a27
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (487920466964648211048685992222082832079624888097036309656635756039153791730767905192921180793277821446653207658797669281171696304206909670720505333019112833367 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P07AtanShifted.hi) = N3.frac (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (487920466960369585188846229936335839548863790928589702241660982465589137815188034530410764151799587410164351615090043797395395043547750319578320285935874408105 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P07AtanShifted.lo) = N3.frac (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P07AtanPositive.lo = N3.frac (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db6035f114a9ab3f
  have hBridge46 : q11EdgeS002G000082P07AtanPositive.hi = N3.frac (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc6b85fb0bb5509f
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P07AtanShifted.hi) = q11EdgeS002G000082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P07AtanShifted.lo) = q11EdgeS002G000082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P07AtanValue_exact : atanI q11EdgeS002G000082P07AtanArgument = q11EdgeS002G000082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P07AtanArgument q11EdgeS002G000082P07AtanMagnitude q11EdgeS002G000082P07AtanPositive q11EdgeS002G000082P07AtanValue
    q11EdgeS002G000082P07AtanMagnitude_exact q11EdgeS002G000082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07AtanArgument = N3.frac (12466077604973069507) (1382527208593750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1382527208593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382527208593749999 rfl
  have hInt7 : (0 : Int) * 1382527208593750000 ≤ (12466077604973069507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12466077604973069507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P07AtanPositive.lo = N3.frac (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db6035f114a9ab3f
  have hBridge10 : q11EdgeS002G000082P07AtanPositive.hi = N3.frac (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc6b85fb0bb5509f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1605665802874 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 228686151480437985596997839314668542970663568981114001696191597401151556718908464371161564903809214870681948449422882143796456589918028306856223117525443428587535535676850176 rfl
  have hInt13 : (615221791890986995429255201589183756694645195932711376151098907874952804947136199185793671129468773553281713559061676130027759354868748741860457178951842410316858106151437401 : Int) * 1099511627776 < ((1605665802874 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192599219755795473073699674667043467919618262344628436710308001672820862878373150842315295978534650154637167797794098995089804327537421779107158383227247771412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P07AtanPositive.lo) = N3.frac (1605665802874) 1099511627776 := root129_rdn_cert (1605665802874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1605665802876 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256047221520979206211081667197356578287232180277950457258931735465755951883453099712834732966241366540322555390607072868740620060216976379296688597427027043696921888300204031 rfl
  have hInt17 : (615221791891395036990565707337667150295940224904334891288918119992317282016066496736227774316463344512772794004116288815652430541560152036602719546531524448312097071760669607 : Int) * 1099511627776 ≤ (1605665802876 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165238149715254252459615846784355432603049651047791981147567863608216467713828515500642127916102498484996560856609908270145640857238473706666692903325664156303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G000082P07AtanPositive.hi) = N3.frac (1605665802876) 1099511627776 := root129_rup_cert (1605665802876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P07AtanValue.lo = N3.frac (802832901437) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G000082P07AtanValue.hi = N3.frac (401416450719) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605665802874 : Int) * 549755813888 = (802832901437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P07AtanPositive.lo) = q11EdgeS002G000082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605665802876 : Int) * 274877906944 = (401416450719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P07AtanPositive.hi) = q11EdgeS002G000082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P07 : EV := ⟨⟨((-206796551681 : Rat) / 274877906944), ((-827186206721 : Rat) / 1099511627776)⟩, ⟨((270963920485 : Rat) / 1099511627776), ((541927840973 : Rat) / 2199023255552)⟩, ⟨((802832901437 : Rat) / 549755813888), ((401416450719 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G000082P07AtU_exact : edge q11EdgeS002G000082P07U q11EdgeS002G000082Y = q11EdgeS002G000082P07 := by
  refine q11Edge082_exact q11EdgeS002G000082P07U q11EdgeS002G000082Y q11EdgeS002G000082P07LogArgument q11EdgeS002G000082P07AtanArgument q11EdgeS002G000082P07LogValue q11EdgeS002G000082P07AtanValue q11EdgeS002G000082P07
    q11EdgeS002G000082P07LogArgument_exact q11EdgeS002G000082P07AtanArgument_exact q11EdgeS002G000082P07LogValue_exact q11EdgeS002G000082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P07U = N3.frac (12466077604973069507) (9802947984650980625) := rfl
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
  have hInt17 : 0 < (9802947984650980625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9802947984650980624 rfl
  have hInt18 : (0 : Int) * 9802947984650980625 ≤ (12466077604973069507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12466077604973069507 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P07LogValue.lo = N3.frac (270963920485) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G000082P07LogValue.hi = N3.frac (541927840973) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270963920485 : Int) * (1099511627776 : Int) = (270963920485 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) = N3.frac (270963920485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (541927840973 : Int) * (2199023255552 : Int) = (541927840973 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) = N3.frac (541927840973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P07AtanValue.lo = N3.frac (802832901437) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G000082P07AtanValue.hi = N3.frac (401416450719) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270963920485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828547707291 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828547707291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10778455295607058370228387840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12466077604973069507 : Int) * (-828547707291 : Int) * (10778455295607058370228387840000 : Int) = (-10328740018512117119823633675537 : Int) * 9802947984650980625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10328740018512117119823633675537) (10778455295607058370228387840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (802832901437 : Int) * (538922764780352918511419392 : Int) = (110993833019091683312421875 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.lo) = N3.frac (110993833019091683312421875) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10778455295607058370228387840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10778455295607058370228387840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10328740018512117119823633675537 : Int) * 538922764780352918511419392 + (110993833019091683312421875 : Int) * 10778455295607058370228387840000) * (10778455295607058370228387840000 : Int) = (-8108863358130283453575196175537 : Int) * 10778455295607058370228387840000 * 538922764780352918511419392 := rfl
  have hBridge57 : ((q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.lo)) = N3.frac (-8108863358130283453575196175537) (10778455295607058370228387840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((541927840973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657095414579 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1657095414579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9802947984650980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21556910591214116740456775680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12466077604973069507 : Int) * (-1657095414579 : Int) * (21556910591214116740456775680000 : Int) = (-20657480036986836006832348142553 : Int) * 9802947984650980625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20657480036986836006832348142553) (21556910591214116740456775680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269461382390176459255709696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (401416450719 : Int) * (269461382390176459255709696 : Int) = (55496916509614968016640625 : Int) * 15684716775441569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.hi) = N3.frac (55496916509614968016640625) (269461382390176459255709696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21556910591214116740456775680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269461382390176459255709696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21556910591214116740456775680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20657480036986836006832348142553 : Int) * 269461382390176459255709696 + (55496916509614968016640625 : Int) * 21556910591214116740456775680000) * (21556910591214116740456775680000 : Int) = (-16217726716217638565501098142553 : Int) * 21556910591214116740456775680000 * 269461382390176459255709696 := rfl
  have hBridge77 : ((q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.hi)) = N3.frac (-16217726716217638565501098142553) (21556910591214116740456775680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10778455295607058370228387840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-827186206724 : Int) * 10778455295607058370228387840000 ≤ (-8108863358130283453575196175537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6423110188530877128271135244288 rfl
  have hInt80 : (-8108863358130283453575196175537 : Int) * 1099511627776 < ((-827186206724 : Int)+1) * 10778455295607058370228387840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4355345107076181241957252595711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.lo))) = N3.frac (-827186206724) 1099511627776 := root129_rdn_cert (-827186206724 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21556910591214116740456775680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-827186206721 : Int)-1) * 21556910591214116740456775680000 < (-16217726716217638565501098142553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16932609999173252508082998607871 rfl
  have hInt84 : (-16217726716217638565501098142553 : Int) * 1099511627776 ≤ (-827186206721 : Int) * 21556910591214116740456775680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4624300592040864232373777072128 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.hi))) = N3.frac (-827186206721) 1099511627776 := root129_rup_cert (-827186206721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P07.g.lo = N3.frac (-206796551681) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-827186206724 : Int) * 274877906944 = (-206796551681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.lo))) = q11EdgeS002G000082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P07.g.hi = N3.frac (-827186206721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-827186206721 : Int) * 1099511627776 = (-827186206721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P07AtanValue.hi))) = q11EdgeS002G000082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P07.l.lo = N3.frac (270963920485) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270963920485 : Int) * 1099511627776 = (270963920485 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.lo) = q11EdgeS002G000082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P07.l.hi = N3.frac (541927840973) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (541927840973 : Int) * 2199023255552 = (541927840973 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P07LogValue.hi) = q11EdgeS002G000082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P07.a.lo = N3.frac (802832901437) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (802832901437 : Int) * 549755813888 = (802832901437 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G000082P07AtanValue.lo = q11EdgeS002G000082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P07.a.hi = N3.frac (401416450719) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (401416450719 : Int) * 274877906944 = (401416450719 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G000082P07AtanValue.hi = q11EdgeS002G000082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P07_exact : edge (q11EdgeS002G000082X - pinnedEdge 7) q11EdgeS002G000082Y = q11EdgeS002G000082P07 := by
  rw [q11EdgeS002G000082P07U_exact]
  exact q11EdgeS002G000082P07AtU_exact

end Li2Lean.P0.Q11Data
end
