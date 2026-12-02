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
def q11EdgeS002G000082P04U : Rat := ((129137464793737497931 : Rat) / 78423583877207845000)
def q11EdgeS002G000082P04LogArgument : Rat := ((16798813228233921443774952089764229280761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082P04AtanArgument : Rat := ((129137464793737497931 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082P04U_exact : q11EdgeS002G000082X - pinnedEdge 4 = q11EdgeS002G000082P04U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (24 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (129137464793737497931 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 4) = N3.frac (129137464793737497931) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P04U = N3.frac (129137464793737497931) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129137464793737497931 : Int) * 78423583877207845000 = (129137464793737497931 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 4) = q11EdgeS002G000082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P04LogArgument_exact : q11EdgeS002G000082P04U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P04LogArgument := by
  have hBridge1 : q11EdgeS002G000082P04U = N3.frac (129137464793737497931) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129137464793737497931 : Int) * (129137464793737497931 : Int) * (6150258508145454250710873329544025000000 : Int) = (16676484813353791759048389589764229280761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082P04U * q11EdgeS002G000082P04U) = N3.frac (16676484813353791759048389589764229280761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04U ^ 2) = (q11EdgeS002G000082P04U * q11EdgeS002G000082P04U) := pow_two q11EdgeS002G000082P04U
  have hBridge8 : (q11EdgeS002G000082P04U ^ 2) = N3.frac (16676484813353791759048389589764229280761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16676484813353791759048389589764229280761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (16798813228233921443774952089764229280761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P04U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (16798813228233921443774952089764229280761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P04LogArgument = N3.frac (16798813228233921443774952089764229280761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16798813228233921443774952089764229280761 : Int) * 6150258508145454250710873329544025000000 = (16798813228233921443774952089764229280761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P04U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P04AtanArgument_exact : q11EdgeS002G000082P04U / q11EdgeS002G000082Y = q11EdgeS002G000082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P04U = N3.frac (129137464793737497931) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129137464793737497931 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (129137464793737497931 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P04U / q11EdgeS002G000082Y) = N3.frac (129137464793737497931) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P04AtanArgument = N3.frac (129137464793737497931) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129137464793737497931 : Int) * 11060217668750000000 = (129137464793737497931 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P04U / q11EdgeS002G000082Y) = q11EdgeS002G000082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P04LogK : Int := 2
def q11EdgeS002G000082P04LogDown : Rat := ((750801387161 : Rat) / 1099511627776)
def q11EdgeS002G000082P04LogUp : Rat := ((375400693581 : Rat) / 549755813888)
def q11EdgeS002G000082P04LogY : Rat := ((-348710240615 : Rat) / 1850313014937)
theorem q11EdgeS002G000082P04LogK_exact : logRed q11EdgeS002G000082P04LogArgument = q11EdgeS002G000082P04LogK := by
  have hBridge1 : q11EdgeS002G000082P04LogArgument = N3.frac (16798813228233921443774952089764229280761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2077387548240954126879897494577875919159 : Int) * 16798813228233921443774952089764229280761 + (5674175382927374161653703997767617619534 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P04LogArgument.num = (16798813228233921443774952089764229280761 : Int) ∧ q11EdgeS002G000082P04LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-2077387548240954126879897494577875919159) (5674175382927374161653703997767617619534) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16798813228233921443774952089764229280761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16798813228233921443774952089764229280761 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16798813228233921443774952089764229280761 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12300517016290908501421746659088050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16798813228233921443774952089764229280761 : Int) * 1 * (12300517016290908501421746659088050000000 : Int) = (16798813228233921443774952089764229280761 : Int) * 6150258508145454250710873329544025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P04LogArgument / pow2z (1 : Int)) = N3.frac (16798813228233921443774952089764229280761) (12300517016290908501421746659088050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12300517016290908501421746659088050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300517016290908501421746659088049999999 rfl
  have hInt41 : (4 : Int) * 12300517016290908501421746659088050000000 < (16798813228233921443774952089764229280761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194371619538130325637869632940487842282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16798813228233921443774952089764229280761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G000082P04LogDown_exact : rdn (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK) = q11EdgeS002G000082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogArgument = N3.frac (16798813228233921443774952089764229280761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16798813228233921443774952089764229280761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (16798813228233921443774952089764229280761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK) = N3.frac (16798813228233921443774952089764229280761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24601034032581817002843493318176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750801387161 : Int) * 24601034032581817002843493318176100000000 ≤ (16798813228233921443774952089764229280761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23082492383959369763429990070556730017536 rfl
  have hInt18 : (16798813228233921443774952089764229280761 : Int) * 1099511627776 < ((750801387161 : Int)+1) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1518541648622447239413503247619369982463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK)) = N3.frac (750801387161) 1099511627776 := root129_rdn_cert (750801387161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P04LogDown = N3.frac (750801387161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750801387161 : Int) * 1099511627776 = (750801387161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK)) = q11EdgeS002G000082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P04LogUp_exact : rup (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK) = q11EdgeS002G000082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogArgument = N3.frac (16798813228233921443774952089764229280761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16798813228233921443774952089764229280761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (16798813228233921443774952089764229280761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK) = N3.frac (16798813228233921443774952089764229280761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24601034032581817002843493318176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750801387162 : Int)-1) * 24601034032581817002843493318176100000000 < (16798813228233921443774952089764229280761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23082492383959369763429990070556730017535 rfl
  have hInt18 : (16798813228233921443774952089764229280761 : Int) * 1099511627776 ≤ (750801387162 : Int) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1518541648622447239413503247619369982464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK)) = N3.frac (750801387162) 1099511627776 := root129_rup_cert (750801387162 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P04LogUp = N3.frac (375400693581) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750801387162 : Int) * 549755813888 = (375400693581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P04LogArgument / pow2z q11EdgeS002G000082P04LogK)) = q11EdgeS002G000082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P04LogY_exact : logCoordinate q11EdgeS002G000082P04LogDown = q11EdgeS002G000082P04LogY := by
  have hBridge1 : q11EdgeS002G000082P04LogDown = N3.frac (750801387161) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750801387161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348710240615 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P04LogDown - (1 : Rat)) = N3.frac (-348710240615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750801387161 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850313014937 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P04LogDown + (1 : Rat)) = N3.frac (1850313014937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348710240615 : Int) * 1099511627776 * (1850313014937 : Int) = (-348710240615 : Int) * 1099511627776 * (1850313014937 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P04LogDown - (1 : Rat)) / (q11EdgeS002G000082P04LogDown + (1 : Rat))) = N3.frac (-348710240615) (1850313014937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P04LogDown = ((q11EdgeS002G000082P04LogDown - (1 : Rat)) / (q11EdgeS002G000082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P04LogDown = N3.frac (-348710240615) (1850313014937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt23 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348710240615 : Int) * 1850313014937 = (-348710240615 : Int) * 1850313014937 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P04LogDown = q11EdgeS002G000082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P04LogH0 : Rat := ((3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468 : Rat) / 3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943)
def q11EdgeS002G000082P04LogH1 : Rat := ((327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309 : Rat) / 961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647)
def q11EdgeS002G000082P04LogH2 : Rat := ((288240487001166694919704572445229969241953569129563220166989291581149709088 : Rat) / 1404556668775099714050750065787855946635762411752906907174479187309947127315)
def q11EdgeS002G000082P04LogH3 : Rat := ((12054644162347106692681231254316077292503953986661 : Rat) / 82050050845100252306563408807299325389110232530727)
def q11EdgeS002G000082P04LogH4 : Rat := ((391460911847330296933916 : Rat) / 3423658253245250785113969)
def q11EdgeS002G000082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P04LogP1 : Rat := ((121598831909771195578225 : Rat) / 3423658253245250785113969)
def q11EdgeS002G000082P04LogP2 : Rat := ((14786275921820789547252686413782923792094150625 : Rat) / 11721435835014321758080486972471332198444318932961)
def q11EdgeS002G000082P04LogP3 : Rat := ((1797993880388983323987366606667997342468475408474977451299887120140625 : Rat) / 40130190536431420401450001879653027046736068907225911633556548208855632209)
def q11EdgeS002G000082P04LogP4 : Rat := ((218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625 : Rat) / 137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521)
def q11EdgeS002G000082P04LogP5 : Rat := ((26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625 : Rat) / 470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849)
def q11EdgeS002G000082P04LogP6 : Rat := ((3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625 : Rat) / 1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681)
theorem q11EdgeS002G000082P04LogH6_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 6 0 = q11EdgeS002G000082P04LogH6 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P04LogH5_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 5 1 = q11EdgeS002G000082P04LogH5 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121598831909771195578225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3423658253245250785113969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH6)) = q11EdgeS002G000082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 5 0 q11EdgeS002G000082P04LogH6 q11EdgeS002G000082P04LogH5 q11EdgeS002G000082P04LogH6_exact hBridge32
theorem q11EdgeS002G000082P04LogH4_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 4 2 = q11EdgeS002G000082P04LogH4 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH4 = N3.frac (391460911847330296933916) (3423658253245250785113969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121598831909771195578225 : Int) * (1 : Int) * (3423658253245250785113969 : Int) = (11054439264524654143475 : Int) * 3423658253245250785113969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH5) = N3.frac (11054439264524654143475) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3423658253245250785113969 + (11054439264524654143475 : Int) * 9) * (3423658253245250785113969 : Int) = (391460911847330296933916 : Int) * 9 * 3423658253245250785113969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH5)) = N3.frac (391460911847330296933916) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391460911847330296933916 : Int) * 3423658253245250785113969 = (391460911847330296933916 : Int) * 3423658253245250785113969 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH5)) = q11EdgeS002G000082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 4 1 q11EdgeS002G000082P04LogH5 q11EdgeS002G000082P04LogH4 q11EdgeS002G000082P04LogH5_exact hBridge32
theorem q11EdgeS002G000082P04LogH3_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 3 3 = q11EdgeS002G000082P04LogH3 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH3 = N3.frac (12054644162347106692681231254316077292503953986661) (82050050845100252306563408807299325389110232530727) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P04LogH4 = N3.frac (391460911847330296933916) (3423658253245250785113969) := rfl
  have hInt19 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11721435835014321758080486972471332198444318932961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121598831909771195578225 : Int) * (391460911847330296933916 : Int) * (11721435835014321758080486972471332198444318932961 : Int) = (47601189618969276371534897406392156294233579100 : Int) * 3423658253245250785113969 * 3423658253245250785113969 := rfl
  have hBridge23 : ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH4) = N3.frac (47601189618969276371534897406392156294233579100) (11721435835014321758080486972471332198444318932961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11721435835014321758080486972471332198444318932961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82050050845100252306563408807299325389110232530727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11721435835014321758080486972471332198444318932961 + (47601189618969276371534897406392156294233579100 : Int) * 7) * (82050050845100252306563408807299325389110232530727 : Int) = (12054644162347106692681231254316077292503953986661 : Int) * 7 * 11721435835014321758080486972471332198444318932961 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH4)) = N3.frac (12054644162347106692681231254316077292503953986661) (82050050845100252306563408807299325389110232530727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82050050845100252306563408807299325389110232530727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82050050845100252306563408807299325389110232530727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12054644162347106692681231254316077292503953986661 : Int) * 82050050845100252306563408807299325389110232530727 = (12054644162347106692681231254316077292503953986661 : Int) * 82050050845100252306563408807299325389110232530727 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH4)) = q11EdgeS002G000082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 3 2 q11EdgeS002G000082P04LogH4 q11EdgeS002G000082P04LogH3 q11EdgeS002G000082P04LogH4_exact hBridge32
theorem q11EdgeS002G000082P04LogH2_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 2 4 = q11EdgeS002G000082P04LogH2 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH2 = N3.frac (288240487001166694919704572445229969241953569129563220166989291581149709088) (1404556668775099714050750065787855946635762411752906907174479187309947127315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P04LogH3 = N3.frac (12054644162347106692681231254316077292503953986661) (82050050845100252306563408807299325389110232530727) := rfl
  have hInt19 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82050050845100252306563408807299325389110232530727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280911333755019942810150013157571189327152482350581381434895837461989425463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121598831909771195578225 : Int) * (12054644162347106692681231254316077292503953986661 : Int) * (280911333755019942810150013157571189327152482350581381434895837461989425463 : Int) = (1465830649229350421910911857531755982960217355796367746418690823832056725 : Int) * 3423658253245250785113969 * 82050050845100252306563408807299325389110232530727 := rfl
  have hBridge23 : ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH3) = N3.frac (1465830649229350421910911857531755982960217355796367746418690823832056725) (280911333755019942810150013157571189327152482350581381434895837461989425463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280911333755019942810150013157571189327152482350581381434895837461989425463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1404556668775099714050750065787855946635762411752906907174479187309947127315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280911333755019942810150013157571189327152482350581381434895837461989425463 + (1465830649229350421910911857531755982960217355796367746418690823832056725 : Int) * 5) * (1404556668775099714050750065787855946635762411752906907174479187309947127315 : Int) = (288240487001166694919704572445229969241953569129563220166989291581149709088 : Int) * 5 * 280911333755019942810150013157571189327152482350581381434895837461989425463 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH3)) = N3.frac (288240487001166694919704572445229969241953569129563220166989291581149709088) (1404556668775099714050750065787855946635762411752906907174479187309947127315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1404556668775099714050750065787855946635762411752906907174479187309947127315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1404556668775099714050750065787855946635762411752906907174479187309947127315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288240487001166694919704572445229969241953569129563220166989291581149709088 : Int) * 1404556668775099714050750065787855946635762411752906907174479187309947127315 = (288240487001166694919704572445229969241953569129563220166989291581149709088 : Int) * 1404556668775099714050750065787855946635762411752906907174479187309947127315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH3)) = q11EdgeS002G000082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 2 3 q11EdgeS002G000082P04LogH3 q11EdgeS002G000082P04LogH2 q11EdgeS002G000082P04LogH3_exact hBridge32
theorem q11EdgeS002G000082P04LogH1_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 1 5 = q11EdgeS002G000082P04LogH1 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH1 = N3.frac (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309) (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P04LogH2 = N3.frac (288240487001166694919704572445229969241953569129563220166989291581149709088) (1404556668775099714050750065787855946635762411752906907174479187309947127315) := rfl
  have hInt19 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1404556668775099714050750065787855946635762411752906907174479187309947127315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121598831909771195578225 : Int) * (288240487001166694919704572445229969241953569129563220166989291581149709088 : Int) * (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) = (7009941305689091642294192180448889175278925546328203359869593159019517319226853912680482139481760 : Int) * 3423658253245250785113969 * 1404556668775099714050750065787855946635762411752906907174479187309947127315 := rfl
  have hBridge23 : ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH2) = N3.frac (7009941305689091642294192180448889175278925546328203359869593159019517319226853912680482139481760) (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 + (7009941305689091642294192180448889175278925546328203359869593159019517319226853912680482139481760 : Int) * 3) * (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) = (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309 : Int) * 3 * 961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH2)) = N3.frac (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309) (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309 : Int) * 961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 = (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309 : Int) * 961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH2)) = q11EdgeS002G000082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 1 4 q11EdgeS002G000082P04LogH2 q11EdgeS002G000082P04LogH1 q11EdgeS002G000082P04LogH2_exact hBridge32
theorem q11EdgeS002G000082P04LogH0_exact : hsum (q11EdgeS002G000082P04LogY ^ 2) 0 6 = q11EdgeS002G000082P04LogH0 := by
  have hBridge1 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt2 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge6 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge8 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P04LogH0 = N3.frac (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468) (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P04LogH1 = N3.frac (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309) (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647) := rfl
  have hInt19 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121598831909771195578225 : Int) * (327591410052524169153090501239298041285850846517804131654978621954483754078115938611082219234679309 : Int) * (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) = (39834732806061816352903534202312764045120114837806374246990855119100682325574315052940391024392218074066975607676698446525 : Int) * 3423658253245250785113969 * 961744406240505232532388927176547456331715762914427784885327086386392710276667254095205211285592647 := rfl
  have hBridge23 : ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH1) = N3.frac (39834732806061816352903534202312764045120114837806374246990855119100682325574315052940391024392218074066975607676698446525) (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 + (39834732806061816352903534202312764045120114837806374246990855119100682325574315052940391024392218074066975607676698446525 : Int) * 1) * (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) = (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468 : Int) * 1 * 3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH1)) = N3.frac (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468) (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468 : Int) * 3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 = (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468 : Int) * 3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P04LogY ^ 2) * q11EdgeS002G000082P04LogH1)) = q11EdgeS002G000082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 0 5 q11EdgeS002G000082P04LogH1 q11EdgeS002G000082P04LogH0 q11EdgeS002G000082P04LogH1_exact hBridge32
theorem q11EdgeS002G000082P04LogP0_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P04LogP0 := by
  have hBridge1 : q11EdgeS002G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P04LogP1_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P04LogP1 := by
  have hBridge1 : q11EdgeS002G000082P04LogP1 = N3.frac (121598831909771195578225) (3423658253245250785113969) := rfl
  have hBridge2 : q11EdgeS002G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt4 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge8 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge10 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121598831909771195578225 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1 * 3423658253245250785113969 := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogP0 * (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121598831909771195578225 : Int) * 3423658253245250785113969 = (121598831909771195578225 : Int) * 3423658253245250785113969 := rfl
  have hBridge19 : (q11EdgeS002G000082P04LogP0 * (q11EdgeS002G000082P04LogY ^ 2)) = q11EdgeS002G000082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 0 q11EdgeS002G000082P04LogP0 q11EdgeS002G000082P04LogP1 q11EdgeS002G000082P04LogP0_exact hBridge19
theorem q11EdgeS002G000082P04LogP2_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P04LogP2 := by
  have hBridge1 : q11EdgeS002G000082P04LogP2 = N3.frac (14786275921820789547252686413782923792094150625) (11721435835014321758080486972471332198444318932961) := rfl
  have hBridge2 : q11EdgeS002G000082P04LogP1 = N3.frac (121598831909771195578225) (3423658253245250785113969) := rfl
  have hBridge3 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt4 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge8 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge10 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge9.trans hBridge8
  have hInt11 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11721435835014321758080486972471332198444318932961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121598831909771195578225 : Int) * (121598831909771195578225 : Int) * (11721435835014321758080486972471332198444318932961 : Int) = (14786275921820789547252686413782923792094150625 : Int) * 3423658253245250785113969 * 3423658253245250785113969 := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogP1 * (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (14786275921820789547252686413782923792094150625) (11721435835014321758080486972471332198444318932961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11721435835014321758080486972471332198444318932961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11721435835014321758080486972471332198444318932961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14786275921820789547252686413782923792094150625 : Int) * 11721435835014321758080486972471332198444318932961 = (14786275921820789547252686413782923792094150625 : Int) * 11721435835014321758080486972471332198444318932961 := rfl
  have hBridge19 : (q11EdgeS002G000082P04LogP1 * (q11EdgeS002G000082P04LogY ^ 2)) = q11EdgeS002G000082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 1 q11EdgeS002G000082P04LogP1 q11EdgeS002G000082P04LogP2 q11EdgeS002G000082P04LogP1_exact hBridge19
theorem q11EdgeS002G000082P04LogP3_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P04LogP3 := by
  have hBridge1 : q11EdgeS002G000082P04LogP3 = N3.frac (1797993880388983323987366606667997342468475408474977451299887120140625) (40130190536431420401450001879653027046736068907225911633556548208855632209) := rfl
  have hBridge2 : q11EdgeS002G000082P04LogP2 = N3.frac (14786275921820789547252686413782923792094150625) (11721435835014321758080486972471332198444318932961) := rfl
  have hBridge3 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt4 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge8 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge10 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge9.trans hBridge8
  have hInt11 : (11721435835014321758080486972471332198444318932961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40130190536431420401450001879653027046736068907225911633556548208855632209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14786275921820789547252686413782923792094150625 : Int) * (121598831909771195578225 : Int) * (40130190536431420401450001879653027046736068907225911633556548208855632209 : Int) = (1797993880388983323987366606667997342468475408474977451299887120140625 : Int) * 11721435835014321758080486972471332198444318932961 * 3423658253245250785113969 := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogP2 * (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (1797993880388983323987366606667997342468475408474977451299887120140625) (40130190536431420401450001879653027046736068907225911633556548208855632209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40130190536431420401450001879653027046736068907225911633556548208855632209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40130190536431420401450001879653027046736068907225911633556548208855632209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1797993880388983323987366606667997342468475408474977451299887120140625 : Int) * 40130190536431420401450001879653027046736068907225911633556548208855632209 = (1797993880388983323987366606667997342468475408474977451299887120140625 : Int) * 40130190536431420401450001879653027046736068907225911633556548208855632209 := rfl
  have hBridge19 : (q11EdgeS002G000082P04LogP2 * (q11EdgeS002G000082P04LogY ^ 2)) = q11EdgeS002G000082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 2 q11EdgeS002G000082P04LogP2 q11EdgeS002G000082P04LogP3 q11EdgeS002G000082P04LogP2_exact hBridge19
theorem q11EdgeS002G000082P04LogP4_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P04LogP4 := by
  have hBridge1 : q11EdgeS002G000082P04LogP4 = N3.frac (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625) (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521) := rfl
  have hBridge2 : q11EdgeS002G000082P04LogP3 = N3.frac (1797993880388983323987366606667997342468475408474977451299887120140625) (40130190536431420401450001879653027046736068907225911633556548208855632209) := rfl
  have hBridge3 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt4 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge8 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge10 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge9.trans hBridge8
  have hInt11 : (40130190536431420401450001879653027046736068907225911633556548208855632209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1797993880388983323987366606667997342468475408474977451299887120140625 : Int) * (121598831909771195578225 : Int) * (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 : Int) = (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625 : Int) * 40130190536431420401450001879653027046736068907225911633556548208855632209 * 3423658253245250785113969 := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogP3 * (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625) (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625 : Int) * 137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 = (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625 : Int) * 137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 := rfl
  have hBridge19 : (q11EdgeS002G000082P04LogP3 * (q11EdgeS002G000082P04LogY ^ 2)) = q11EdgeS002G000082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 3 q11EdgeS002G000082P04LogP3 q11EdgeS002G000082P04LogP4 q11EdgeS002G000082P04LogP3_exact hBridge19
theorem q11EdgeS002G000082P04LogP5_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P04LogP5 := by
  have hBridge1 : q11EdgeS002G000082P04LogP5 = N3.frac (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625) (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849) := rfl
  have hBridge2 : q11EdgeS002G000082P04LogP4 = N3.frac (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625) (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521) := rfl
  have hBridge3 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt4 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge8 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge10 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge9.trans hBridge8
  have hInt11 : (137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218633955636217239679175473126243847119307230677776636374653260773653001042697204340187890625 : Int) * (121598831909771195578225 : Int) * (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 : Int) = (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625 : Int) * 137392058034357890361769846739506779475959394702061112126475298055198958610952464870743601612227521 * 3423658253245250785113969 := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogP4 * (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625) (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625 : Int) * 470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 = (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625 : Int) * 470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 := rfl
  have hBridge19 : (q11EdgeS002G000082P04LogP4 * (q11EdgeS002G000082P04LogY ^ 2)) = q11EdgeS002G000082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 4 q11EdgeS002G000082P04LogP4 q11EdgeS002G000082P04LogP5 q11EdgeS002G000082P04LogP4_exact hBridge19
theorem q11EdgeS002G000082P04LogP6_exact : (q11EdgeS002G000082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P04LogP6 := by
  have hBridge1 : q11EdgeS002G000082P04LogP6 = N3.frac (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625) (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681) := rfl
  have hBridge2 : q11EdgeS002G000082P04LogP5 = N3.frac (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625) (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849) := rfl
  have hBridge3 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hInt4 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge8 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge10 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge9.trans hBridge8
  have hInt11 : (470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26585633621176752820192514996299767444894965383816771988692848416720520858860558119531361964001374133040689931640625 : Int) * (121598831909771195578225 : Int) * (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 : Int) = (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625 : Int) * 470383453419679858994092756520543250011153672606951780971066479109107053224481603719985481627813291283360655655997943340849 * 3423658253245250785113969 := rfl
  have hBridge15 : (q11EdgeS002G000082P04LogP5 * (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625) (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625 : Int) * 1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 = (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625 : Int) * 1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 := rfl
  have hBridge19 : (q11EdgeS002G000082P04LogP5 * (q11EdgeS002G000082P04LogY ^ 2)) = q11EdgeS002G000082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04LogY ^ 2) 5 q11EdgeS002G000082P04LogP5 q11EdgeS002G000082P04LogP6 q11EdgeS002G000082P04LogP5_exact hBridge19
def q11EdgeS002G000082P04LogPositive : QI := ⟨((1104804816645 : Rat) / 1099511627776), ((276201204593 : Rat) / 274877906944)⟩
theorem q11EdgeS002G000082P04LogPositive_exact : logPos q11EdgeS002G000082P04LogArgument q11EdgeS002G000082P04LogK = q11EdgeS002G000082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P04LogArgument q11EdgeS002G000082P04LogK q11EdgeS002G000082P04LogDown q11EdgeS002G000082P04LogUp q11EdgeS002G000082P04LogY q11EdgeS002G000082P04LogH0 q11EdgeS002G000082P04LogP6 q11EdgeS002G000082P04LogPositive
    q11EdgeS002G000082P04LogDown_exact q11EdgeS002G000082P04LogUp_exact q11EdgeS002G000082P04LogY_exact q11EdgeS002G000082P04LogH0_exact q11EdgeS002G000082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04LogDown = N3.frac (750801387161) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P04LogUp = N3.frac (375400693581) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082P04LogY = N3.frac (-348710240615) (1850313014937) := rfl
  have hBridge7 : q11EdgeS002G000082P04LogH0 = N3.frac (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468) (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943) := rfl
  have hBridge8 : q11EdgeS002G000082P04LogP6 = N3.frac (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625) (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750801387161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750801387160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850313014937 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850313014936 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348710240615 : Int) * 1 < (0 : Int) * 1850313014937 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348710240614 rfl
  have hBridge16 : q11EdgeS002G000082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082P04LogY) = N3.frac (348710240615) (1850313014937) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348710240615) (1850313014937))
  have hInt18 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348710240615 : Int) * (3332518906743820829311552829846115514123195823086468841044456208882850054896945541092838762419085257057591565199662301832468 : Int) * (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) = (-1162083469824674507553680432094923094352984046221245521511312512511369342990079838663035174896558039456751881613168701788744671699287820 : Int) * 1850313014937 * 3292684173937759012958649295643802750078075708248662466797465353763749372571371226039898371394693038983524589591985603385943 := rfl
  have hBridge22 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0) = N3.frac (-1162083469824674507553680432094923094352984046221245521511312512511369342990079838663035174896558039456751881613168701788744671699287820) (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1162083469824674507553680432094923094352984046221245521511312512511369342990079838663035174896558039456751881613168701788744671699287820 : Int) * (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) = (-2324166939649349015107360864189846188705968092442491043022625025022738685980159677326070349793116078913503763226337403577489343398575640 : Int) * 1 * 6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) = N3.frac (-2324166939649349015107360864189846188705968092442491043022625025022738685980159677326070349793116078913503763226337403577489343398575640) (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2979803645438311496246304132115554615407475248923910664853127853453136087002519092217409361333358982459593435403424792900181232724464193552535042535255520375097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348710240615 : Int) * (3232781993916233672053992738551113444565961698757208129561605257786488365344168377888791355048077409604485269414181932919987652519775390625 : Int) * (2979803645438311496246304132115554615407475248923910664853127853453136087002519092217409361333358982459593435403424792900181232724464193552535042535255520375097 : Int) = (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * 1850313014937 * 1610432192490289933118798495778855514693303471331626980717649199067190254046692785232530511494569152497557983188466598901945587003984169421078219681 := rfl
  have hBridge32 : ((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) = N3.frac (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375) (2979803645438311496246304132115554615407475248923910664853127853453136087002519092217409361333358982459593435403424792900181232724464193552535042535255520375097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850313014937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348710240615 : Int) * (-348710240615 : Int) * (3423658253245250785113969 : Int) = (121598831909771195578225 : Int) * 1850313014937 * 1850313014937 := rfl
  have hBridge37 : (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) = N3.frac (121598831909771195578225) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082P04LogY ^ 2) = (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogY) := pow_two q11EdgeS002G000082P04LogY
  have hBridge39 : (q11EdgeS002G000082P04LogY ^ 2) = N3.frac (121598831909771195578225) (3423658253245250785113969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3423658253245250785113969 - (121598831909771195578225 : Int) * 1) * (3423658253245250785113969 : Int) = (3302059421335479589535744 : Int) * 1 * 3423658253245250785113969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2)) = N3.frac (3302059421335479589535744) (3423658253245250785113969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2979803645438311496246304132115554615407475248923910664853127853453136087002519092217409361333358982459593435403424792900181232724464193552535042535255520375097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3423658253245250785113969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2873969296387170751896035806862493878199127314537852605566221059111531440319641370747958185534774618113472265763903755457565651763456970345859847659934997020672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3302059421335479589535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * 3423658253245250785113969 * (2873969296387170751896035806862493878199127314537852605566221059111531440319641370747958185534774618113472265763903755457565651763456970345859847659934997020672 : Int) = (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * 2979803645438311496246304132115554615407475248923910664853127853453136087002519092217409361333358982459593435403424792900181232724464193552535042535255520375097 * (3302059421335479589535744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))) = N3.frac (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375) (2873969296387170751896035806862493878199127314537852605566221059111531440319641370747958185534774618113472265763903755457565651763456970345859847659934997020672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2873969296387170751896035806862493878199127314537852605566221059111531440319641370747958185534774618113472265763903755457565651763456970345859847659934997020672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) = (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * 1 * 2873969296387170751896035806862493878199127314537852605566221059111531440319641370747958185534774618113472265763903755457565651763456970345859847659934997020672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2)))) = N3.frac (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375) (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G000082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G000082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375400693581 : Int) * 1099511627776 - (750801387161 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G000082P04LogUp - q11EdgeS002G000082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750801387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750801387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750801387161 : Int) = (1 : Int) * 1099511627776 * (750801387161 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082P04LogUp - q11EdgeS002G000082P04LogDown) / q11EdgeS002G000082P04LogDown) = N3.frac (1) (750801387161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2324166939649349015107360864189846188705968092442491043022625025022738685980159677326070349793116078913503763226337403577489343398575640 : Int) * 1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 - (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * 6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591) * (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) = (-548181239686274324295686607984088251438782848213611255594127789824605499602004259677325613249860515946487939549414382311091691646900756035896809630766398639815 : Int) * 6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 * 1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) = N3.frac (-548181239686274324295686607984088251438782848213611255594127789824605499602004259677325613249860515946487939549414382311091691646900756035896809630766398639815) (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (685207676026146591161736442294715375470907047876799727813296570566065654830847113310803934463208822754257265511489809860602772656311266504731141962989568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-548181239686274324295686607984088251438782848213611255594127789824605499602004259677325613249860515946487939549414382311091691646900756035896809630766398639815 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336) * (685207676026146591161736442294715375470907047876799727813296570566065654830847113310803934463208822754257265511489809860602772656311266504731141962989568000000000000000000000 : Int) = (688506352958842705478669343767791908880012567005039661449444198674050870496998488679152179020607357718796514809585710642407748106620965624313236905968203273406497862723901837 : Int) * 1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogK : Rat) * L2.lo)) = N3.frac (688506352958842705478669343767791908880012567005039661449444198674050870496998488679152179020607357718796514809585710642407748106620965624313236905968203273406497862723901837) (685207676026146591161736442294715375470907047876799727813296570566065654830847113310803934463208822754257265511489809860602772656311266504731141962989568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2324166939649349015107360864189846188705968092442491043022625025022738685980159677326070349793116078913503763226337403577489343398575640 : Int) * 1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 + (1127304186954369309936512809131621555730757968212500193325061463908375460175062982340674679130346968396325970280642481921914683852999887510599365234375 : Int) * 6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591) * (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 : Int) = (-182727079143888650128982662703687544391846578917365106389709134391494190595084446442399882856170385895264667585587480583268909267690462776632344869855889390355 : Int) * 6092496381114120198652863630733916126936696175872924249037689777672404381979775985466134478628390634563252257238622452493343307934830591 * 1436984648193585375948017903431246939099563657268926302783110529555765720159820685373979092767387309056736132881951877728782825881728485172929923829967498510336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) = N3.frac (-182727079143888650128982662703687544391846578917365106389709134391494190595084446442399882856170385895264667585587480583268909267690462776632344869855889390355) (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750801387161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-182727079143888650128982662703687544391846578917365106389709134391494190595084446442399882856170385895264667585587480583268909267690462776632344869855889390355 : Int) * 750801387161 + (1 : Int) * 478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112) * (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 : Int) = (-182727079143250671975342836459493360527752102964768989794200411218276612243748913025018330591856890272529503883643115339822343167538381145174076107947583666963 : Int) * 478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 * 750801387161 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogUp - q11EdgeS002G000082P04LogDown) / q11EdgeS002G000082P04LogDown)) = N3.frac (-182727079143250671975342836459493360527752102964768989794200411218276612243748913025018330591856890272529503883643115339822343167538381145174076107947583666963) (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (228402558675382197053912147431571791823635682625599909271098856855355218276949037770267978154402940918085755170496603286867590885437088834910380654329856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-182727079143250671975342836459493360527752102964768989794200411218276612243748913025018330591856890272529503883643115339822343167538381145174076107947583666963 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112) * (228402558675382197053912147431571791823635682625599909271098856855355218276949037770267978154402940918085755170496603286867590885437088834910380654329856000000000000000000000 : Int) = (229502118011612130141661078059404321972363581664708410291314201930681331418489633590673367731099803917302598112419780596873732911323847398248020865521770165841236695204908241 : Int) * 478994882731195125316005967810415646366521219089642100927703509851921906719940228457993030922462436352245377627317292576260941960576161724309974609989166170112 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogUp - q11EdgeS002G000082P04LogDown) / q11EdgeS002G000082P04LogDown)) + ((q11EdgeS002G000082P04LogK : Rat) * L2.hi)) = N3.frac (229502118011612130141661078059404321972363581664708410291314201930681331418489633590673367731099803917302598112419780596873732911323847398248020865521770165841236695204908241) (228402558675382197053912147431571791823635682625599909271098856855355218276949037770267978154402940918085755170496603286867590885437088834910380654329856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (685207676026146591161736442294715375470907047876799727813296570566065654830847113310803934463208822754257265511489809860602772656311266504731141962989568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104804816645 : Int) * 685207676026146591161736442294715375470907047876799727813296570566065654830847113310803934463208822754257265511489809860602772656311266504731141962989568000000000000000000000 ≤ (688506352958842705478669343767791908880012567005039661449444198674050870496998488679152179020607357718796514809585710642407748106620965624313236905968203273406497862723901837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80890159661475743366959244307095057681467519563321977336143827558678898456240838395333412192771953422693872794310522890811523830367871142461980153470677579022302061906624512 rfl
  have hInt115 : (688506352958842705478669343767791908880012567005039661449444198674050870496998488679152179020607357718796514809585710642407748106620965624313236905968203273406497862723901837 : Int) * 1099511627776 < ((1104804816645 : Int)+1) * 685207676026146591161736442294715375470907047876799727813296570566065654830847113310803934463208822754257265511489809860602772656311266504731141962989568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604317516364670847794777197987620317789439528313477750477152743007386756374606274915470522270436869331563392717179286969791248825943395362269161809518890420977697938093375487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogK : Rat) * L2.lo))) = N3.frac (1104804816645) 1099511627776 := root129_rdn_cert (1104804816645 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (228402558675382197053912147431571791823635682625599909271098856855355218276949037770267978154402940918085755170496603286867590885437088834910380654329856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104804818372 : Int)-1) * 228402558675382197053912147431571791823635682625599909271098856855355218276949037770267978154402940918085755170496603286867590885437088834910380654329856000000000000000000000 < (229502118011612130141661078059404321972363581664708410291314201930681331418489633590673367731099803917302598112419780596873732911323847398248020865521770165841236695204908241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160003116850184071470397660004241354214543894629696971403342477526726842858949817080840328873824211597744074069228572355488916734548849550885217806467055129651433926626902015 rfl
  have hInt119 : (229502118011612130141661078059404321972363581664708410291314201930681331418489633590673367731099803917302598112419780596873732911323847398248020865521770165841236695204908241 : Int) * 1099511627776 ≤ (1104804818372 : Int) * 228402558675382197053912147431571791823635682625599909271098856855355218276949037770267978154402940918085755170496603286867590885437088834910380654329856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68399441825198125583514487427330437609091787995902937867756379328628375417999220689427649280578729320341681101268030931378674150888239284025162847862800870348566073373097984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogUp - q11EdgeS002G000082P04LogDown) / q11EdgeS002G000082P04LogDown)) + ((q11EdgeS002G000082P04LogK : Rat) * L2.hi))) = N3.frac (1104804818372) 1099511627776 := root129_rup_cert (1104804818372 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082P04LogPositive.lo = N3.frac (1104804816645) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082P04LogPositive.hi = N3.frac (276201204593) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104804816645 : Int) * 1099511627776 = (1104804816645 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogK : Rat) * L2.lo))) = q11EdgeS002G000082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104804818372 : Int) * 274877906944 = (276201204593 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082P04LogY * q11EdgeS002G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P04LogY) * q11EdgeS002G000082P04LogP6) / ((1 : Rat) - (q11EdgeS002G000082P04LogY ^ 2))))) + ((q11EdgeS002G000082P04LogUp - q11EdgeS002G000082P04LogDown) / q11EdgeS002G000082P04LogDown)) + ((q11EdgeS002G000082P04LogK : Rat) * L2.hi))) = q11EdgeS002G000082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082P04LogValue : QI := ⟨((1104804816645 : Rat) / 1099511627776), ((276201204593 : Rat) / 274877906944)⟩
theorem q11EdgeS002G000082P04LogValue_exact : logI q11EdgeS002G000082P04LogArgument = q11EdgeS002G000082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P04LogArgument q11EdgeS002G000082P04LogK q11EdgeS002G000082P04LogPositive q11EdgeS002G000082P04LogValue q11EdgeS002G000082P04LogK_exact q11EdgeS002G000082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04LogArgument = N3.frac (16798813228233921443774952089764229280761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (16798813228233921443774952089764229280761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16798813228233921443774952089764229280760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P04LogPositive.lo = N3.frac (1104804816645) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P04LogPositive.hi = N3.frac (276201204593) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G000082P04LogValue.lo = N3.frac (1104804816645) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P04LogValue.hi = N3.frac (276201204593) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1104804816645 : Int) * 1099511627776 = (1104804816645 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P04LogPositive.lo = q11EdgeS002G000082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276201204593 : Int) * 274877906944 = (276201204593 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G000082P04LogPositive.hi = q11EdgeS002G000082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P04AtanMagnitude : Rat := ((129137464793737497931 : Rat) / 11060217668750000000)
def q11EdgeS002G000082P04AtanReduced : Rat := ((11060217668750000000 : Rat) / 129137464793737497931)
def q11EdgeS002G000082P04AtanRatio : Rat := ((11060217668750000000 : Rat) / 129137464793737497931)
def q11EdgeS002G000082P04AtanDown : Rat := ((94169712499 : Rat) / 1099511627776)
def q11EdgeS002G000082P04AtanUp : Rat := ((23542428125 : Rat) / 274877906944)
def q11EdgeS002G000082P04AtanIndex : Nat := 0
theorem q11EdgeS002G000082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P04AtanArgument = q11EdgeS002G000082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P04AtanArgument = N3.frac (129137464793737497931) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (129137464793737497931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129137464793737497931 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P04AtanMagnitude = N3.frac (129137464793737497931) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129137464793737497931 : Int) * 11060217668750000000 = (129137464793737497931 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082P04AtanArgument = q11EdgeS002G000082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P04AtanMagnitude = q11EdgeS002G000082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P04AtanMagnitude = N3.frac (129137464793737497931) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (129137464793737497931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118077247124987497930 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (129137464793737497931 : Int) = (11060217668750000000 : Int) * 1 * (129137464793737497931 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P04AtanMagnitude) = N3.frac (11060217668750000000) (129137464793737497931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P04AtanReduced = N3.frac (11060217668750000000) (129137464793737497931) := rfl
  have hInt14 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 129137464793737497931 = (11060217668750000000 : Int) * 129137464793737497931 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P04AtanMagnitude) = q11EdgeS002G000082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P04AtanIndex_exact : atIdx q11EdgeS002G000082P04AtanReduced = q11EdgeS002G000082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P04AtanReduced = N3.frac (11060217668750000000) (129137464793737497931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129137464793737497931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129137464793737497930 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 129137464793737497931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40655723443737497930 rfl
  have hBridge13 : q11EdgeS002G000082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P04AtanIndex]
theorem q11EdgeS002G000082P04AtanRatio_exact : (q11EdgeS002G000082P04AtanReduced - (q11EdgeS002G000082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P04AtanReduced * ((q11EdgeS002G000082P04AtanIndex : Rat) / 4)) = q11EdgeS002G000082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P04AtanReduced = N3.frac (11060217668750000000) (129137464793737497931) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 129137464793737497931) * (129137464793737497931 : Int) = (11060217668750000000 : Int) * 129137464793737497931 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P04AtanReduced - ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (129137464793737497931) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129137464793737497931 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P04AtanReduced * ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P04AtanReduced * ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (129137464793737497931 : Int) = (11060217668750000000 : Int) * 129137464793737497931 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P04AtanReduced - ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P04AtanReduced * ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (129137464793737497931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P04AtanRatio = N3.frac (11060217668750000000) (129137464793737497931) := rfl
  have hInt35 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129137464793737497931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 129137464793737497931 = (11060217668750000000 : Int) * 129137464793737497931 := rfl
  have hBridge38 : ((q11EdgeS002G000082P04AtanReduced - ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P04AtanReduced * ((q11EdgeS002G000082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P04AtanDown_exact : rdn q11EdgeS002G000082P04AtanRatio = q11EdgeS002G000082P04AtanDown := by
  have hBridge1 : q11EdgeS002G000082P04AtanRatio = N3.frac (11060217668750000000) (129137464793737497931) := rfl
  have hInt2 : 0 < (129137464793737497931 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94169712499 : Int) * 129137464793737497931 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48193951362122660431 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((94169712499 : Int)+1) * 129137464793737497931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80943513431614837499 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P04AtanRatio) = N3.frac (94169712499) 1099511627776 := root129_rdn_cert (94169712499 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94169712499 : Int) * 1099511627776 = (94169712499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P04AtanRatio) = q11EdgeS002G000082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P04AtanUp_exact : rup q11EdgeS002G000082P04AtanRatio = q11EdgeS002G000082P04AtanUp := by
  have hBridge1 : q11EdgeS002G000082P04AtanRatio = N3.frac (11060217668750000000) (129137464793737497931) := rfl
  have hInt2 : 0 < (129137464793737497931 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94169712500 : Int)-1) * 129137464793737497931 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48193951362122660430 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (94169712500 : Int) * 129137464793737497931 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80943513431614837500 rfl
  have hBridge5 : (rup q11EdgeS002G000082P04AtanRatio) = N3.frac (94169712500) 1099511627776 := root129_rup_cert (94169712500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P04AtanUp = N3.frac (23542428125) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94169712500 : Int) * 274877906944 = (23542428125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P04AtanRatio) = q11EdgeS002G000082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P04AtanH0 : Rat := ((8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G000082P04AtanH1 : Rat := ((2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G000082P04AtanH2 : Rat := ((1218045950189390052757258342080868814279910232841513468850223369895293984093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G000082P04AtanH3 : Rat := ((143868124435349356735547481139207361551381901929135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G000082P04AtanH4 : Rat := ((13218372602991622070342927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P04AtanP1 : Rat := ((8867934752144316825001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082P04AtanP2 : Rat := ((78640266768288885879470168015482369258650001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082P04AtanP3 : Rat := ((697376754592408856283146689251455732608169257015636206299825475001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082P04AtanP4 : Rat := ((6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082P04AtanP5 : Rat := ((54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082P04AtanP6 : Rat := ((486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082P04AtanH6_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 6 0 = q11EdgeS002G000082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P04AtanH5_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 5 1 = q11EdgeS002G000082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8867934752144316825001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH6)) = q11EdgeS002G000082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P04AtanDown ^ 2) 5 0 q11EdgeS002G000082P04AtanH6 q11EdgeS002G000082P04AtanH5 q11EdgeS002G000082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b7abbc0c3c2e29e : q11EdgeS002G000082P04AtanH4 = N3.frac (13218372602991622070342927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanH4_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 4 2 = q11EdgeS002G000082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH4 = N3.frac (13218372602991622070342927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b7abbc0c3c2e29e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8867934752144316825001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8867934752144316825001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH5) = N3.frac (-8867934752144316825001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8867934752144316825001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218372602991622070342927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH5)) = N3.frac (13218372602991622070342927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13218372602991622070342927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218372602991622070342927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH5)) = q11EdgeS002G000082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P04AtanDown ^ 2) 4 1 q11EdgeS002G000082P04AtanH5 q11EdgeS002G000082P04AtanH4 q11EdgeS002G000082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bac253ea09720fe0 : q11EdgeS002G000082P04AtanH3 = N3.frac (143868124435349356735547481139207361551381901929135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanH3_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 3 3 = q11EdgeS002G000082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH3 = N3.frac (143868124435349356735547481139207361551381901929135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac253ea09720fe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P04AtanH4 = N3.frac (13218372602991622070342927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b7abbc0c3c2e29e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8867934752144316825001 : Int) * (13218372602991622070342927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-117219665772861738088188185672093913507917117927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH4) = N3.frac (-117219665772861738088188185672093913507917117927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-117219665772861738088188185672093913507917117927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143868124435349356735547481139207361551381901929135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH4)) = N3.frac (143868124435349356735547481139207361551381901929135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143868124435349356735547481139207361551381901929135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143868124435349356735547481139207361551381901929135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH4)) = q11EdgeS002G000082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P04AtanDown ^ 2) 3 2 q11EdgeS002G000082P04AtanH4 q11EdgeS002G000082P04AtanH3 q11EdgeS002G000082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_81e71e5423508b59 : q11EdgeS002G000082P04AtanH2 = N3.frac (1218045950189390052757258342080868814279910232841513468850223369895293984093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanH2_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 2 4 = q11EdgeS002G000082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH2 = N3.frac (1218045950189390052757258342080868814279910232841513468850223369895293984093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81e71e5423508b59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P04AtanH3 = N3.frac (143868124435349356735547481139207361551381901929135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac253ea09720fe0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8867934752144316825001 : Int) * (143868124435349356735547481139207361551381901929135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1275813140406057528793365186794743437707221538658093825609945520098304135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH3) = N3.frac (-1275813140406057528793365186794743437707221538658093825609945520098304135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1275813140406057528793365186794743437707221538658093825609945520098304135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218045950189390052757258342080868814279910232841513468850223369895293984093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH3)) = N3.frac (1218045950189390052757258342080868814279910232841513468850223369895293984093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218045950189390052757258342080868814279910232841513468850223369895293984093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218045950189390052757258342080868814279910232841513468850223369895293984093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH3)) = q11EdgeS002G000082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P04AtanDown ^ 2) 2 3 q11EdgeS002G000082P04AtanH3 q11EdgeS002G000082P04AtanH2 q11EdgeS002G000082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98f6d25152df7f8d : q11EdgeS002G000082P04AtanH1 = N3.frac (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanH1_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 1 5 = q11EdgeS002G000082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH1 = N3.frac (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98f6d25152df7f8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P04AtanH2 = N3.frac (1218045950189390052757258342080868814279910232841513468850223369895293984093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81e71e5423508b59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8867934752144316825001 : Int) * (1218045950189390052757258342080868814279910232841513468850223369895293984093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10801552011393137554765863639031539962192481948116141173595943167109070273547789533531797558709093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH2) = N3.frac (-10801552011393137554765863639031539962192481948116141173595943167109070273547789533531797558709093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10801552011393137554765863639031539962192481948116141173595943167109070273547789533531797558709093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH2)) = N3.frac (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH2)) = q11EdgeS002G000082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P04AtanDown ^ 2) 1 4 q11EdgeS002G000082P04AtanH2 q11EdgeS002G000082P04AtanH1 q11EdgeS002G000082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e7489b5060f5386 : q11EdgeS002G000082P04AtanH0 = N3.frac (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanH0_exact : hsum (-q11EdgeS002G000082P04AtanDown ^ 2) 0 6 = q11EdgeS002G000082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge8 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (-8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P04AtanH0 = N3.frac (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e7489b5060f5386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P04AtanH1 = N3.frac (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98f6d25152df7f8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8867934752144316825001 : Int) * (2456263474477258007611484206986801152403931241373817808115237113867554713003092045742989412853036187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21781984225739621465370643987276207637014059640225642438927360778223293636905150439707289488544901161528177987530799311187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH1) = N3.frac (-21781984225739621465370643987276207637014059640225642438927360778223293636905150439707289488544901161528177987530799311187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21781984225739621465370643987276207637014059640225642438927360778223293636905150439707289488544901161528177987530799311187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH1)) = N3.frac (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P04AtanDown ^ 2)) * q11EdgeS002G000082P04AtanH1)) = q11EdgeS002G000082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P04AtanDown ^ 2) 0 5 q11EdgeS002G000082P04AtanH1 q11EdgeS002G000082P04AtanH0 q11EdgeS002G000082P04AtanH1_exact hBridge33
theorem q11EdgeS002G000082P04AtanP0_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35f355c9196a982e : q11EdgeS002G000082P04AtanP1 = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanP1_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP1 = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35f355c9196a982e
  have hBridge2 : q11EdgeS002G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge10 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8867934752144316825001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04AtanP0 * (q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8867934752144316825001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8867934752144316825001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P04AtanP0 * (q11EdgeS002G000082P04AtanDown ^ 2)) = q11EdgeS002G000082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04AtanDown ^ 2) 0 q11EdgeS002G000082P04AtanP0 q11EdgeS002G000082P04AtanP1 q11EdgeS002G000082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08245f95851c9a06 : q11EdgeS002G000082P04AtanP2 = N3.frac (78640266768288885879470168015482369258650001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanP2_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP2 = N3.frac (78640266768288885879470168015482369258650001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08245f95851c9a06
  have hBridge2 : q11EdgeS002G000082P04AtanP1 = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35f355c9196a982e
  have hBridge3 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge10 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8867934752144316825001 : Int) * (8867934752144316825001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78640266768288885879470168015482369258650001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04AtanP1 * (q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (78640266768288885879470168015482369258650001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78640266768288885879470168015482369258650001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78640266768288885879470168015482369258650001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P04AtanP1 * (q11EdgeS002G000082P04AtanDown ^ 2)) = q11EdgeS002G000082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04AtanDown ^ 2) 1 q11EdgeS002G000082P04AtanP1 q11EdgeS002G000082P04AtanP2 q11EdgeS002G000082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b60f11b25441bf8b : q11EdgeS002G000082P04AtanP3 = N3.frac (697376754592408856283146689251455732608169257015636206299825475001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanP3_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP3 = N3.frac (697376754592408856283146689251455732608169257015636206299825475001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b60f11b25441bf8b
  have hBridge2 : q11EdgeS002G000082P04AtanP2 = N3.frac (78640266768288885879470168015482369258650001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08245f95851c9a06
  have hBridge3 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge10 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78640266768288885879470168015482369258650001 : Int) * (8867934752144316825001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (697376754592408856283146689251455732608169257015636206299825475001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04AtanP2 * (q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (697376754592408856283146689251455732608169257015636206299825475001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697376754592408856283146689251455732608169257015636206299825475001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (697376754592408856283146689251455732608169257015636206299825475001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P04AtanP2 * (q11EdgeS002G000082P04AtanDown ^ 2)) = q11EdgeS002G000082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04AtanDown ^ 2) 2 q11EdgeS002G000082P04AtanP2 q11EdgeS002G000082P04AtanP3 q11EdgeS002G000082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_115a161e8d5bf06d : q11EdgeS002G000082P04AtanP4 = N3.frac (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanP4_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP4 = N3.frac (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115a161e8d5bf06d
  have hBridge2 : q11EdgeS002G000082P04AtanP3 = N3.frac (697376754592408856283146689251455732608169257015636206299825475001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b60f11b25441bf8b
  have hBridge3 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge10 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697376754592408856283146689251455732608169257015636206299825475001 : Int) * (8867934752144316825001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04AtanP3 * (q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P04AtanP3 * (q11EdgeS002G000082P04AtanDown ^ 2)) = q11EdgeS002G000082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04AtanDown ^ 2) 3 q11EdgeS002G000082P04AtanP3 q11EdgeS002G000082P04AtanP4 q11EdgeS002G000082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bc7b072e1f528a4 : q11EdgeS002G000082P04AtanP5 = N3.frac (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanP5_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP5 = N3.frac (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bc7b072e1f528a4
  have hBridge2 : q11EdgeS002G000082P04AtanP4 = N3.frac (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115a161e8d5bf06d
  have hBridge3 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge10 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6184291557387641291078168069521986597843918618034291533203377423201526581564561017300001 : Int) * (8867934752144316825001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04AtanP4 * (q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P04AtanP4 * (q11EdgeS002G000082P04AtanDown ^ 2)) = q11EdgeS002G000082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04AtanDown ^ 2) 4 q11EdgeS002G000082P04AtanP4 q11EdgeS002G000082P04AtanP5 q11EdgeS002G000082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ca14323487e33ea : q11EdgeS002G000082P04AtanP6 = N3.frac (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanP6_exact : (q11EdgeS002G000082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P04AtanP6 = N3.frac (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ca14323487e33ea
  have hBridge2 : q11EdgeS002G000082P04AtanP5 = N3.frac (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bc7b072e1f528a4
  have hBridge3 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94169712499 : Int) * (94169712499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8867934752144316825001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P04AtanDown ^ 2) = (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanDown) := pow_two q11EdgeS002G000082P04AtanDown
  have hBridge10 : (q11EdgeS002G000082P04AtanDown ^ 2) = N3.frac (8867934752144316825001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54841894019150563862904908149135466662999204726289015982104533148795356472634462205766854582651822777834125001 : Int) * (8867934752144316825001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P04AtanP5 * (q11EdgeS002G000082P04AtanDown ^ 2)) = N3.frac (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P04AtanP5 * (q11EdgeS002G000082P04AtanDown ^ 2)) = q11EdgeS002G000082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P04AtanDown ^ 2) 5 q11EdgeS002G000082P04AtanP5 q11EdgeS002G000082P04AtanP6 q11EdgeS002G000082P04AtanP5_exact hBridge19
def q11EdgeS002G000082P04AtanSeries : QI := ⟨((13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Rat) / (45045 * 2 ^ 520)), ((13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G000082P04AtanShifted : QI := ⟨((13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Rat) / (45045 * 2 ^ 520)), ((13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G000082P04AtanPositive : QI := ⟨((4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G000082P04AtanValue : QI := ⟨((1633168362535 : Rat) / 1099511627776), ((1633168362537 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bcfabea5390569a7 : q11EdgeS002G000082P04AtanSeries.lo = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dc58a0ac47a8429 : q11EdgeS002G000082P04AtanSeries.hi = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanSeries_exact : atser q11EdgeS002G000082P04AtanRatio = q11EdgeS002G000082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P04AtanRatio q11EdgeS002G000082P04AtanDown q11EdgeS002G000082P04AtanUp q11EdgeS002G000082P04AtanH0 q11EdgeS002G000082P04AtanP6 q11EdgeS002G000082P04AtanSeries
    q11EdgeS002G000082P04AtanDown_exact q11EdgeS002G000082P04AtanUp_exact q11EdgeS002G000082P04AtanH0_exact q11EdgeS002G000082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04AtanDown = N3.frac (94169712499) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P04AtanUp = N3.frac (23542428125) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G000082P04AtanH0 = N3.frac (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e7489b5060f5386
  have hBridge7 : q11EdgeS002G000082P04AtanP6 = N3.frac (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ca14323487e33ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94169712499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94169712499 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (94169712499 : Int) * (8925713843345398641692389287003159936915416512513033829519307309635120716651449588952013859627132684763876312898039265236653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (840531906476180514442717413953475168563839749864189631716094148717968490480225849783202871868150428263940230086404523108148818207025847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanH0) = N3.frac (840531906476180514442717413953475168563839749864189631716094148717968490480225849783202871868150428263940230086404523108148818207025847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94169712499 : Int) * (486334337845840846822134939114759725761410882092467538493874223630576200658026787341373064890819959133511190386222287871575275950001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) = N3.frac (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) / (13 : Rat)) = N3.frac (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((840531906476180514442717413953475168563839749864189631716094148717968490480225849783202871868150428263940230086404523108148818207025847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanH0) - ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) / (13 : Rat))) = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((840531906476180514442717413953475168563839749864189631716094148717968490480225849783202871868150428263940230086404523108148818207025847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45797964773334367528151145005819792942416146635257655633458351111958192801678117180577714088670986375973677955069805619572258370448183268762499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13209829411336682427228110838933050422865716557042580473486739194011056723490146778692067894336462705127996902070780971654025595660201532260668855352552074962971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanH0) + ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) / (13 : Rat))) = N3.frac (13209829411336682427228110838933050422865716557042580473486739194011056723490146778692067894336462705127996902070780971654025595660201532260668855352552074962971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23542428125 : Int) * 1099511627776 - (94169712499 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082P04AtanUp - q11EdgeS002G000082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13209829411336682427228110838933050422865716557042580473486739194011056723490146778692067894336462705127996902070780971654025595660201532260668855352552074962971 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanH0) + ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P04AtanUp - q11EdgeS002G000082P04AtanDown)) = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P04AtanSeries.lo = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcfabea5390569a7
  have hBridge52 : q11EdgeS002G000082P04AtanSeries.hi = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dc58a0ac47a8429
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanH0) - ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) / (13 : Rat))) = q11EdgeS002G000082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanH0) + ((q11EdgeS002G000082P04AtanDown * q11EdgeS002G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P04AtanUp - q11EdgeS002G000082P04AtanDown)) = q11EdgeS002G000082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_578cd613e77f46e7 : q11EdgeS002G000082P04AtanShifted.lo = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52c57fdbcb39f799 : q11EdgeS002G000082P04AtanShifted.hi = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanShifted_exact : atanS q11EdgeS002G000082P04AtanReduced = q11EdgeS002G000082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P04AtanReduced q11EdgeS002G000082P04AtanRatio q11EdgeS002G000082P04AtanIndex q11EdgeS002G000082P04AtanSeries q11EdgeS002G000082P04AtanShifted
    q11EdgeS002G000082P04AtanIndex_exact q11EdgeS002G000082P04AtanRatio_exact q11EdgeS002G000082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04AtanSeries.lo = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcfabea5390569a7
  have hBridge5 : q11EdgeS002G000082P04AtanSeries.hi = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dc58a0ac47a8429
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P04AtanSeries.lo) = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P04AtanSeries.hi) = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P04AtanShifted.lo = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_578cd613e77f46e7
  have hBridge17 : q11EdgeS002G000082P04AtanShifted.hi = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c57fdbcb39f799
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P04AtanSeries.lo) = q11EdgeS002G000082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P04AtanSeries.hi) = q11EdgeS002G000082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_148d49fdc3467018 : q11EdgeS002G000082P04AtanPositive.lo = N3.frac (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7c858d95f2c690b : q11EdgeS002G000082P04AtanPositive.hi = N3.frac (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P04AtanPositive_exact : atanP q11EdgeS002G000082P04AtanMagnitude = q11EdgeS002G000082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P04AtanMagnitude q11EdgeS002G000082P04AtanReduced q11EdgeS002G000082P04AtanShifted q11EdgeS002G000082P04AtanPositive
    q11EdgeS002G000082P04AtanReduced_exact q11EdgeS002G000082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04AtanMagnitude = N3.frac (129137464793737497931) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (129137464793737497931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118077247124987497930 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P04AtanShifted.lo = N3.frac (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_578cd613e77f46e7
  have hBridge24 : q11EdgeS002G000082P04AtanShifted.hi = N3.frac (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c57fdbcb39f799
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13209829411477301590677094708995634470081749733285026076823082819501507448736471648667204236694781893540491897911675375766389356988526986325142396164173915940891 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P04AtanShifted.hi) = N3.frac (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13209829411336365047332231631766080335430826225877489529590556858457516857116940908415952264984401301569362412135195474065796961907257896510161649442499550844901 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P04AtanShifted.lo) = N3.frac (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P04AtanPositive.lo = N3.frac (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_148d49fdc3467018
  have hBridge46 : q11EdgeS002G000082P04AtanPositive.hi = N3.frac (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7c858d95f2c690b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P04AtanShifted.hi) = q11EdgeS002G000082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P04AtanShifted.lo) = q11EdgeS002G000082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P04AtanValue_exact : atanI q11EdgeS002G000082P04AtanArgument = q11EdgeS002G000082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P04AtanArgument q11EdgeS002G000082P04AtanMagnitude q11EdgeS002G000082P04AtanPositive q11EdgeS002G000082P04AtanValue
    q11EdgeS002G000082P04AtanMagnitude_exact q11EdgeS002G000082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04AtanArgument = N3.frac (129137464793737497931) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (129137464793737497931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129137464793737497931 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P04AtanPositive.lo = N3.frac (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_148d49fdc3467018
  have hBridge10 : q11EdgeS002G000082P04AtanPositive.hi = N3.frac (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7c858d95f2c690b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1633168362535 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2645108835350781838401852387689381759095625754651915412267748357300009345686227983095623263543259677953956524783617458021869106200064805495909238102240671680112748749737951232 rfl
  have hInt13 : (4380317095015423559146046844679455681870472329897495501457487289242346851385637389224815591153312471412361993733664945363552393747530239685265542066541815200063656462298343057 : Int) * 1099511627776 < ((1633168362535 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 303888763302852372293030210182602317136347064628281656577748836217797591494743323398714762633147377223277288946901409950334720222123345105834432403028166719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P04AtanPositive.lo) = N3.frac (1633168362535) 1099511627776 := root129_rdn_cert (1633168362535 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1633168362537 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2651764790397096299103971400827989603228158013012421721488307514784906499763210332072739718982929072771867591990561008903357519880534991940273207054139123385878453218101428223 rfl
  have hInt17 : (4380317095018111710393413275033211869713400697724798242334873005562029517630811124968315040949049721437935366256218731694213655800978768507986759157058715370339029783086405999 : Int) * 1099511627776 ≤ (1633168362537 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297232808256537911590911197043994473003814806267775347357189678732900437417760974421598307193477982405366221739957859068846306541653158661470463451129715014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G000082P04AtanPositive.hi) = N3.frac (1633168362537) 1099511627776 := root129_rup_cert (1633168362537 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P04AtanValue.lo = N3.frac (1633168362535) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082P04AtanValue.hi = N3.frac (1633168362537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633168362535 : Int) * 1099511627776 = (1633168362535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P04AtanPositive.lo) = q11EdgeS002G000082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633168362537 : Int) * 1099511627776 = (1633168362537 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P04AtanPositive.hi) = q11EdgeS002G000082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P04 : EV := ⟨⟨((-670577616913 : Rat) / 1099511627776), ((-335288807745 : Rat) / 549755813888)⟩, ⟨((1104804816645 : Rat) / 2199023255552), ((276201204593 : Rat) / 549755813888)⟩, ⟨((1633168362535 : Rat) / 1099511627776), ((1633168362537 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082P04AtU_exact : edge q11EdgeS002G000082P04U q11EdgeS002G000082Y = q11EdgeS002G000082P04 := by
  refine q11Edge082_exact q11EdgeS002G000082P04U q11EdgeS002G000082Y q11EdgeS002G000082P04LogArgument q11EdgeS002G000082P04AtanArgument q11EdgeS002G000082P04LogValue q11EdgeS002G000082P04AtanValue q11EdgeS002G000082P04
    q11EdgeS002G000082P04LogArgument_exact q11EdgeS002G000082P04AtanArgument_exact q11EdgeS002G000082P04LogValue_exact q11EdgeS002G000082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P04U = N3.frac (129137464793737497931) (78423583877207845000) := rfl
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
  have hInt17 : 0 < (78423583877207845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78423583877207844999 rfl
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (129137464793737497931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129137464793737497931 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P04LogValue.lo = N3.frac (1104804816645) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P04LogValue.hi = N3.frac (276201204593) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1104804816645 : Int) * (2199023255552 : Int) = (1104804816645 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) = N3.frac (1104804816645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (276201204593 : Int) * (549755813888 : Int) = (276201204593 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) = N3.frac (276201204593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P04AtanValue.lo = N3.frac (1633168362535) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082P04AtanValue.hi = N3.frac (1633168362537) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1104804816645 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094218438907 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1094218438907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129137464793737497931 : Int) * (-1094218438907 : Int) * (172455284729712933923654205440000 : Int) = (-141304595131011117736006962401417 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) - (1 : Rat))) = N3.frac (-141304595131011117736006962401417) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1633168362535 : Int) * (1077845529560705837022838784 : Int) = (225789969741913906753515625 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.lo) = N3.frac (225789969741913906753515625) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-141304595131011117736006962401417 : Int) * 1077845529560705837022838784 + (225789969741913906753515625 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-105178199972304892655444462401417 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.lo)) = N3.frac (-105178199972304892655444462401417) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((276201204593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273554609295 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) - (1 : Rat)) = N3.frac (-273554609295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8622764236485646696182710272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129137464793737497931 : Int) * (-273554609295 : Int) * (8622764236485646696182710272000 : Int) = (-7065229745399535801861115173729 : Int) * 78423583877207845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) - (1 : Rat))) = N3.frac (-7065229745399535801861115173729) (8622764236485646696182710272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1633168362537 : Int) * (1077845529560705837022838784 : Int) = (225789969742190412195234375 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.hi) = N3.frac (225789969742190412195234375) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8622764236485646696182710272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8622764236485646696182710272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7065229745399535801861115173729 : Int) * 1077845529560705837022838784 + (225789969742190412195234375 : Int) * 8622764236485646696182710272000) * (8622764236485646696182710272000 : Int) = (-5258909987462012504299240173729 : Int) * 8622764236485646696182710272000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.hi)) = N3.frac (-5258909987462012504299240173729) (8622764236485646696182710272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-670577616913 : Int) * 172455284729712933923654205440000 ≤ (-105178199972304892655444462401417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5187910960783800878485007761408 rfl
  have hInt80 : (-105178199972304892655444462401417 : Int) * 1099511627776 < ((-670577616913 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167267373768929133045169197678591 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.lo))) = N3.frac (-670577616913) 1099511627776 := root129_rdn_cert (-670577616913 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8622764236485646696182710272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-670577615490 : Int)-1) * 8622764236485646696182710272000 < (-5258909987462012504299240173729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1797063806360224642726201655295 rfl
  have hInt84 : (-5258909987462012504299240173729 : Int) * 1099511627776 ≤ (-670577615490 : Int) * 8622764236485646696182710272000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6825700430125422053456508616704 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.hi))) = N3.frac (-670577615490) 1099511627776 := root129_rup_cert (-670577615490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P04.g.lo = N3.frac (-670577616913) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-670577616913 : Int) * 1099511627776 = (-670577616913 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.lo))) = q11EdgeS002G000082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P04.g.hi = N3.frac (-335288807745) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-670577615490 : Int) * 549755813888 = (-335288807745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P04AtanValue.hi))) = q11EdgeS002G000082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P04.l.lo = N3.frac (1104804816645) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1104804816645 : Int) * 2199023255552 = (1104804816645 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.lo) = q11EdgeS002G000082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P04.l.hi = N3.frac (276201204593) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (276201204593 : Int) * 549755813888 = (276201204593 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P04LogValue.hi) = q11EdgeS002G000082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P04.a.lo = N3.frac (1633168362535) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633168362535 : Int) * 1099511627776 = (1633168362535 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082P04AtanValue.lo = q11EdgeS002G000082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P04.a.hi = N3.frac (1633168362537) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633168362537 : Int) * 1099511627776 = (1633168362537 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082P04AtanValue.hi = q11EdgeS002G000082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P04_exact : edge (q11EdgeS002G000082X - pinnedEdge 4) q11EdgeS002G000082Y = q11EdgeS002G000082P04 := by
  rw [q11EdgeS002G000082P04U_exact]
  exact q11EdgeS002G000082P04AtU_exact

end Li2Lean.P0.Q11Data
end
