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
def q11EdgeS000G033082P06U : Rat := ((1757050392769918481361 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082P06LogArgument : Rat := ((3092638005958527407340178954965228504412321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082P06AtanArgument : Rat := ((1757050392769918481361 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082P06U_exact : q11EdgeS000G033082X - pinnedEdge 6 = q11EdgeS000G033082P06U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (32 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (1757050392769918481361 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 6) = N3.frac (1757050392769918481361) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P06U = N3.frac (1757050392769918481361) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757050392769918481361 : Int) * 1250825601834534445000 = (1757050392769918481361 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 6) = q11EdgeS000G033082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P06LogArgument_exact : q11EdgeS000G033082P06U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P06LogArgument := by
  have hBridge1 : q11EdgeS000G033082P06U = N3.frac (1757050392769918481361) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757050392769918481361 : Int) * (1757050392769918481361 : Int) * (1564564686204725299141100629891458025000000 : Int) = (3087226082732924803559553954965228504412321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082P06U * q11EdgeS000G033082P06U) = N3.frac (3087226082732924803559553954965228504412321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06U ^ 2) = (q11EdgeS000G033082P06U * q11EdgeS000G033082P06U) := pow_two q11EdgeS000G033082P06U
  have hBridge8 : (q11EdgeS000G033082P06U ^ 2) = N3.frac (3087226082732924803559553954965228504412321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3087226082732924803559553954965228504412321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (3092638005958527407340178954965228504412321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P06U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (3092638005958527407340178954965228504412321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P06LogArgument = N3.frac (3092638005958527407340178954965228504412321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3092638005958527407340178954965228504412321 : Int) * 1564564686204725299141100629891458025000000 = (3092638005958527407340178954965228504412321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P06U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P06AtanArgument_exact : q11EdgeS000G033082P06U / q11EdgeS000G033082Y = q11EdgeS000G033082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P06U = N3.frac (1757050392769918481361) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757050392769918481361 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (1757050392769918481361 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P06U / q11EdgeS000G033082Y) = N3.frac (1757050392769918481361) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P06AtanArgument = N3.frac (1757050392769918481361) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1757050392769918481361 : Int) * 73565774825000000000 = (1757050392769918481361 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P06U / q11EdgeS000G033082Y) = q11EdgeS000G033082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P06LogK : Int := 1
def q11EdgeS000G033082P06LogDown : Rat := ((1086689313019 : Rat) / 1099511627776)
def q11EdgeS000G033082P06LogUp : Rat := ((271672328255 : Rat) / 274877906944)
def q11EdgeS000G033082P06LogY : Rat := ((-12822314757 : Rat) / 2186200940795)
theorem q11EdgeS000G033082P06LogK_exact : logRed q11EdgeS000G033082P06LogArgument = q11EdgeS000G033082P06LogK := by
  have hBridge1 : q11EdgeS000G033082P06LogArgument = N3.frac (3092638005958527407340178954965228504412321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-308573585925875824354320998516606575237919 : Int) * 3092638005958527407340178954965228504412321 + (609950108093134289405504204505917064035994 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P06LogArgument.num = (3092638005958527407340178954965228504412321 : Int) ∧ q11EdgeS000G033082P06LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (-308573585925875824354320998516606575237919) (609950108093134289405504204505917064035994) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3092638005958527407340178954965228504412321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3092638005958527407340178954965228504412321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3092638005958527407340178954965228504412321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3129129372409450598282201259782916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3092638005958527407340178954965228504412321 : Int) * 1 * (3129129372409450598282201259782916050000000 : Int) = (3092638005958527407340178954965228504412321 : Int) * 1564564686204725299141100629891458025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P06LogArgument / pow2z (1 : Int)) = N3.frac (3092638005958527407340178954965228504412321) (3129129372409450598282201259782916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3129129372409450598282201259782916050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129129372409450598282201259782916049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3092638005958527407340178954965228504412321 : Int) * 3 ≤ (4 : Int) * 3129129372409450598282201259782916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3238603471762220171108268174235978686763037 rfl
  have hBridge42 : (q11EdgeS000G033082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3129129372409450598282201259782916050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129129372409450598282201259782916049999999 rfl
  have hInt45 : (2 : Int) * 3129129372409450598282201259782916050000000 ≤ (3092638005958527407340178954965228504412321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019655273056681025456134345329853413236963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3092638005958527407340178954965228504412321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G033082P06LogDown_exact : rdn (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK) = q11EdgeS000G033082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogArgument = N3.frac (3092638005958527407340178954965228504412321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129129372409450598282201259782916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3092638005958527407340178954965228504412321 : Int) * 1 * (3129129372409450598282201259782916050000000 : Int) = (3092638005958527407340178954965228504412321 : Int) * 1564564686204725299141100629891458025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK) = N3.frac (3092638005958527407340178954965228504412321) (3129129372409450598282201259782916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129129372409450598282201259782916050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086689313019 : Int) * 3129129372409450598282201259782916050000000 ≤ (3092638005958527407340178954965228504412321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2182773362005344852363594919136006030228096 rfl
  have hInt18 : (3092638005958527407340178954965228504412321 : Int) * 1099511627776 < ((1086689313019 : Int)+1) * 3129129372409450598282201259782916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946356010404105745918606340646910019771903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK)) = N3.frac (1086689313019) 1099511627776 := root129_rdn_cert (1086689313019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P06LogDown = N3.frac (1086689313019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086689313019 : Int) * 1099511627776 = (1086689313019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK)) = q11EdgeS000G033082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P06LogUp_exact : rup (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK) = q11EdgeS000G033082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogArgument = N3.frac (3092638005958527407340178954965228504412321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129129372409450598282201259782916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3092638005958527407340178954965228504412321 : Int) * 1 * (3129129372409450598282201259782916050000000 : Int) = (3092638005958527407340178954965228504412321 : Int) * 1564564686204725299141100629891458025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK) = N3.frac (3092638005958527407340178954965228504412321) (3129129372409450598282201259782916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129129372409450598282201259782916050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086689313020 : Int)-1) * 3129129372409450598282201259782916050000000 < (3092638005958527407340178954965228504412321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182773362005344852363594919136006030228095 rfl
  have hInt18 : (3092638005958527407340178954965228504412321 : Int) * 1099511627776 ≤ (1086689313020 : Int) * 3129129372409450598282201259782916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946356010404105745918606340646910019771904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK)) = N3.frac (1086689313020) 1099511627776 := root129_rup_cert (1086689313020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P06LogUp = N3.frac (271672328255) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086689313020 : Int) * 274877906944 = (271672328255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P06LogArgument / pow2z q11EdgeS000G033082P06LogK)) = q11EdgeS000G033082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P06LogY_exact : logCoordinate q11EdgeS000G033082P06LogDown = q11EdgeS000G033082P06LogY := by
  have hBridge1 : q11EdgeS000G033082P06LogDown = N3.frac (1086689313019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086689313019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12822314757 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P06LogDown - (1 : Rat)) = N3.frac (-12822314757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086689313019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186200940795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P06LogDown + (1 : Rat)) = N3.frac (2186200940795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12822314757 : Int) * 1099511627776 * (2186200940795 : Int) = (-12822314757 : Int) * 1099511627776 * (2186200940795 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P06LogDown - (1 : Rat)) / (q11EdgeS000G033082P06LogDown + (1 : Rat))) = N3.frac (-12822314757) (2186200940795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P06LogDown = ((q11EdgeS000G033082P06LogDown - (1 : Rat)) / (q11EdgeS000G033082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P06LogDown = N3.frac (-12822314757) (2186200940795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt23 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12822314757 : Int) * 2186200940795 = (-12822314757 : Int) * 2186200940795 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P06LogDown = q11EdgeS000G033082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P06LogH0 : Rat := ((27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724 : Rat) / 27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875)
def q11EdgeS000G033082P06LogH1 : Rat := ((5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603 : Rat) / 17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625)
def q11EdgeS000G033082P06LogH2 : Rat := ((240200448080096624765821849829058418465150808567816459207110181376769294624 : Rat) / 1200972730384559344832963301433969114729002193603075884327260985591960171875)
def q11EdgeS000G033082P06LogH3 : Rat := ((251283870246756286177219659036551062920657801441607 : Rat) / 1758940029605907281441082126588785877658221091248125)
def q11EdgeS000G033082P06LogH4 : Rat := ((52575699794663922267273716 : Rat) / 473167980799761366427970475)
def q11EdgeS000G033082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P06LogP1 : Rat := ((164411755727579969049 : Rat) / 4779474553532943095232025)
def q11EdgeS000G033082P06LogP2 : Rat := ((27031225421425424757756153351343797964401 : Rat) / 22843377007868925733001066579075141268288585600625)
def q11EdgeS000G033082P06LogP3 : Rat := ((4444251231004546841520391561253465809752614079251988783824649 : Rat) / 109179339125869031348451209221269919520818381236643262211569180508360015625)
def q11EdgeS000G033082P06LogP4 : Rat := ((730687147783916132294342785004549513853080838111315237317929786755828271263288801 : Rat) / 521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625)
def q11EdgeS000G033082P06LogP5 : Rat := ((120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249 : Rat) / 2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625)
def q11EdgeS000G033082P06LogP6 : Rat := ((19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201 : Rat) / 11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625)
theorem q11EdgeS000G033082P06LogH6_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 6 0 = q11EdgeS000G033082P06LogH6 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P06LogH5_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 5 1 = q11EdgeS000G033082P06LogH5 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (164411755727579969049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4779474553532943095232025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH6)) = q11EdgeS000G033082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 5 0 q11EdgeS000G033082P06LogH6 q11EdgeS000G033082P06LogH5 q11EdgeS000G033082P06LogH6_exact hBridge32
theorem q11EdgeS000G033082P06LogH4_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 4 2 = q11EdgeS000G033082P06LogH4 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH4 = N3.frac (52575699794663922267273716) (473167980799761366427970475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52574220088862374047552275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (164411755727579969049 : Int) * (1 : Int) * (52574220088862374047552275 : Int) = (164411755727579969049 : Int) * 4779474553532943095232025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH5) = N3.frac (164411755727579969049) (52574220088862374047552275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52574220088862374047552275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473167980799761366427970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52574220088862374047552275 + (164411755727579969049 : Int) * 9) * (473167980799761366427970475 : Int) = (52575699794663922267273716 : Int) * 9 * 52574220088862374047552275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH5)) = N3.frac (52575699794663922267273716) (473167980799761366427970475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473167980799761366427970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473167980799761366427970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52575699794663922267273716 : Int) * 473167980799761366427970475 = (52575699794663922267273716 : Int) * 473167980799761366427970475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH5)) = q11EdgeS000G033082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 4 1 q11EdgeS000G033082P06LogH5 q11EdgeS000G033082P06LogH4 q11EdgeS000G033082P06LogH5_exact hBridge32
theorem q11EdgeS000G033082P06LogH3_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 3 3 = q11EdgeS000G033082P06LogH3 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH3 = N3.frac (251283870246756286177219659036551062920657801441607) (1758940029605907281441082126588785877658221091248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P06LogH4 = N3.frac (52575699794663922267273716) (473167980799761366427970475) := rfl
  have hInt19 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473167980799761366427970475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251277147086558183063011732369826553951174441606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (164411755727579969049 : Int) * (52575699794663922267273716 : Int) * (251277147086558183063011732369826553951174441606875 : Int) = (960451456871873458275238103501281354765690676 : Int) * 4779474553532943095232025 * 473167980799761366427970475 := rfl
  have hBridge23 : ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH4) = N3.frac (960451456871873458275238103501281354765690676) (251277147086558183063011732369826553951174441606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251277147086558183063011732369826553951174441606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1758940029605907281441082126588785877658221091248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251277147086558183063011732369826553951174441606875 + (960451456871873458275238103501281354765690676 : Int) * 7) * (1758940029605907281441082126588785877658221091248125 : Int) = (251283870246756286177219659036551062920657801441607 : Int) * 7 * 251277147086558183063011732369826553951174441606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH4)) = N3.frac (251283870246756286177219659036551062920657801441607) (1758940029605907281441082126588785877658221091248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1758940029605907281441082126588785877658221091248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1758940029605907281441082126588785877658221091248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251283870246756286177219659036551062920657801441607 : Int) * 1758940029605907281441082126588785877658221091248125 = (251283870246756286177219659036551062920657801441607 : Int) * 1758940029605907281441082126588785877658221091248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH4)) = q11EdgeS000G033082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 3 2 q11EdgeS000G033082P06LogH4 q11EdgeS000G033082P06LogH3 q11EdgeS000G033082P06LogH4_exact hBridge32
theorem q11EdgeS000G033082P06LogH2_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 2 4 = q11EdgeS000G033082P06LogH2 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH2 = N3.frac (240200448080096624765821849829058418465150808567816459207110181376769294624) (1200972730384559344832963301433969114729002193603075884327260985591960171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P06LogH3 = N3.frac (251283870246756286177219659036551062920657801441607) (1758940029605907281441082126588785877658221091248125) := rfl
  have hInt19 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1758940029605907281441082126588785877658221091248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (164411755727579969049 : Int) * (251283870246756286177219659036551062920657801441607 : Int) * (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) = (5902003184755799229189542264595519350369847201282341657984258377260249 : Int) * 4779474553532943095232025 * 1758940029605907281441082126588785877658221091248125 := rfl
  have hBridge23 : ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH3) = N3.frac (5902003184755799229189542264595519350369847201282341657984258377260249) (1200972730384559344832963301433969114729002193603075884327260985591960171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1200972730384559344832963301433969114729002193603075884327260985591960171875 + (5902003184755799229189542264595519350369847201282341657984258377260249 : Int) * 5) * (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) = (240200448080096624765821849829058418465150808567816459207110181376769294624 : Int) * 5 * 1200972730384559344832963301433969114729002193603075884327260985591960171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH3)) = N3.frac (240200448080096624765821849829058418465150808567816459207110181376769294624) (1200972730384559344832963301433969114729002193603075884327260985591960171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240200448080096624765821849829058418465150808567816459207110181376769294624 : Int) * 1200972730384559344832963301433969114729002193603075884327260985591960171875 = (240200448080096624765821849829058418465150808567816459207110181376769294624 : Int) * 1200972730384559344832963301433969114729002193603075884327260985591960171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH3)) = q11EdgeS000G033082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 2 3 q11EdgeS000G033082P06LogH3 q11EdgeS000G033082P06LogH2 q11EdgeS000G033082P06LogH3_exact hBridge32
theorem q11EdgeS000G033082P06LogH1_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 1 5 = q11EdgeS000G033082P06LogH1 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH1 = N3.frac (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603) (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P06LogH2 = N3.frac (240200448080096624765821849829058418465150808567816459207110181376769294624) (1200972730384559344832963301433969114729002193603075884327260985591960171875) := rfl
  have hInt19 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1200972730384559344832963301433969114729002193603075884327260985591960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5740018604359981416967903430000452895507709223560381770835724602110459427461231188172769012004296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (164411755727579969049 : Int) * (240200448080096624765821849829058418465150808567816459207110181376769294624 : Int) * (5740018604359981416967903430000452895507709223560381770835724602110459427461231188172769012004296875 : Int) = (39491777395400101226997868067787972949054100823991055959016116805944952806086484710143482092576 : Int) * 4779474553532943095232025 * 1200972730384559344832963301433969114729002193603075884327260985591960171875 := rfl
  have hBridge23 : ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH2) = N3.frac (39491777395400101226997868067787972949054100823991055959016116805944952806086484710143482092576) (5740018604359981416967903430000452895507709223560381770835724602110459427461231188172769012004296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5740018604359981416967903430000452895507709223560381770835724602110459427461231188172769012004296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5740018604359981416967903430000452895507709223560381770835724602110459427461231188172769012004296875 + (39491777395400101226997868067787972949054100823991055959016116805944952806086484710143482092576 : Int) * 3) * (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 : Int) = (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603 : Int) * 3 * 5740018604359981416967903430000452895507709223560381770835724602110459427461231188172769012004296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH2)) = N3.frac (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603) (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603 : Int) * 17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 = (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603 : Int) * 17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH2)) = q11EdgeS000G033082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 1 4 q11EdgeS000G033082P06LogH2 q11EdgeS000G033082P06LogH1 q11EdgeS000G033082P06LogH2_exact hBridge32
theorem q11EdgeS000G033082P06LogH0_exact : hsum (q11EdgeS000G033082P06LogY ^ 2) 0 6 = q11EdgeS000G033082P06LogH0 := by
  have hBridge1 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt2 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge6 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge8 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P06LogH0 = N3.frac (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724) (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P06LogH1 = N3.frac (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603) (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625) := rfl
  have hInt19 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (164411755727579969049 : Int) * (5740137079692167617271584423604656259426556385862853744003601650460877262319649447626899442450574603 : Int) * (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) = (314582005129724298829744689379228144845840578417342327691567100631374549241473110591012507196909971358560897121001820849 : Int) * 4779474553532943095232025 * 17220055813079944250903710290001358686523127670681145312507173806331378282383693564518307036012890625 := rfl
  have hBridge23 : ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH1) = N3.frac (314582005129724298829744689379228144845840578417342327691567100631374549241473110591012507196909971358560897121001820849) (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 + (314582005129724298829744689379228144845840578417342327691567100631374549241473110591012507196909971358560897121001820849 : Int) * 1) * (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) = (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724 : Int) * 1 * 27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH1)) = N3.frac (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724) (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724 : Int) * 27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 = (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724 : Int) * 27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P06LogY ^ 2) * q11EdgeS000G033082P06LogH1)) = q11EdgeS000G033082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 0 5 q11EdgeS000G033082P06LogH1 q11EdgeS000G033082P06LogH0 q11EdgeS000G033082P06LogH1_exact hBridge32
theorem q11EdgeS000G033082P06LogP0_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P06LogP0 := by
  have hBridge1 : q11EdgeS000G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P06LogP1_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P06LogP1 := by
  have hBridge1 : q11EdgeS000G033082P06LogP1 = N3.frac (164411755727579969049) (4779474553532943095232025) := rfl
  have hBridge2 : q11EdgeS000G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt4 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge8 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge10 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (164411755727579969049 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 1 * 4779474553532943095232025 := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogP0 * (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164411755727579969049 : Int) * 4779474553532943095232025 = (164411755727579969049 : Int) * 4779474553532943095232025 := rfl
  have hBridge19 : (q11EdgeS000G033082P06LogP0 * (q11EdgeS000G033082P06LogY ^ 2)) = q11EdgeS000G033082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 0 q11EdgeS000G033082P06LogP0 q11EdgeS000G033082P06LogP1 q11EdgeS000G033082P06LogP0_exact hBridge19
theorem q11EdgeS000G033082P06LogP2_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P06LogP2 := by
  have hBridge1 : q11EdgeS000G033082P06LogP2 = N3.frac (27031225421425424757756153351343797964401) (22843377007868925733001066579075141268288585600625) := rfl
  have hBridge2 : q11EdgeS000G033082P06LogP1 = N3.frac (164411755727579969049) (4779474553532943095232025) := rfl
  have hBridge3 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt4 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge8 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge10 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge9.trans hBridge8
  have hInt11 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22843377007868925733001066579075141268288585600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164411755727579969049 : Int) * (164411755727579969049 : Int) * (22843377007868925733001066579075141268288585600625 : Int) = (27031225421425424757756153351343797964401 : Int) * 4779474553532943095232025 * 4779474553532943095232025 := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogP1 * (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (27031225421425424757756153351343797964401) (22843377007868925733001066579075141268288585600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22843377007868925733001066579075141268288585600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22843377007868925733001066579075141268288585600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27031225421425424757756153351343797964401 : Int) * 22843377007868925733001066579075141268288585600625 = (27031225421425424757756153351343797964401 : Int) * 22843377007868925733001066579075141268288585600625 := rfl
  have hBridge19 : (q11EdgeS000G033082P06LogP1 * (q11EdgeS000G033082P06LogY ^ 2)) = q11EdgeS000G033082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 1 q11EdgeS000G033082P06LogP1 q11EdgeS000G033082P06LogP2 q11EdgeS000G033082P06LogP1_exact hBridge19
theorem q11EdgeS000G033082P06LogP3_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P06LogP3 := by
  have hBridge1 : q11EdgeS000G033082P06LogP3 = N3.frac (4444251231004546841520391561253465809752614079251988783824649) (109179339125869031348451209221269919520818381236643262211569180508360015625) := rfl
  have hBridge2 : q11EdgeS000G033082P06LogP2 = N3.frac (27031225421425424757756153351343797964401) (22843377007868925733001066579075141268288585600625) := rfl
  have hBridge3 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt4 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge8 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge10 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge9.trans hBridge8
  have hInt11 : (22843377007868925733001066579075141268288585600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109179339125869031348451209221269919520818381236643262211569180508360015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27031225421425424757756153351343797964401 : Int) * (164411755727579969049 : Int) * (109179339125869031348451209221269919520818381236643262211569180508360015625 : Int) = (4444251231004546841520391561253465809752614079251988783824649 : Int) * 22843377007868925733001066579075141268288585600625 * 4779474553532943095232025 := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogP2 * (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (4444251231004546841520391561253465809752614079251988783824649) (109179339125869031348451209221269919520818381236643262211569180508360015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109179339125869031348451209221269919520818381236643262211569180508360015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109179339125869031348451209221269919520818381236643262211569180508360015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4444251231004546841520391561253465809752614079251988783824649 : Int) * 109179339125869031348451209221269919520818381236643262211569180508360015625 = (4444251231004546841520391561253465809752614079251988783824649 : Int) * 109179339125869031348451209221269919520818381236643262211569180508360015625 := rfl
  have hBridge19 : (q11EdgeS000G033082P06LogP2 * (q11EdgeS000G033082P06LogY ^ 2)) = q11EdgeS000G033082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 2 q11EdgeS000G033082P06LogP2 q11EdgeS000G033082P06LogP3 q11EdgeS000G033082P06LogP2_exact hBridge19
theorem q11EdgeS000G033082P06LogP4_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P06LogP4 := by
  have hBridge1 : q11EdgeS000G033082P06LogP4 = N3.frac (730687147783916132294342785004549513853080838111315237317929786755828271263288801) (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625) := rfl
  have hBridge2 : q11EdgeS000G033082P06LogP3 = N3.frac (4444251231004546841520391561253465809752614079251988783824649) (109179339125869031348451209221269919520818381236643262211569180508360015625) := rfl
  have hBridge3 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt4 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge8 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge10 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge9.trans hBridge8
  have hInt11 : (109179339125869031348451209221269919520818381236643262211569180508360015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4444251231004546841520391561253465809752614079251988783824649 : Int) * (164411755727579969049 : Int) * (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 : Int) = (730687147783916132294342785004549513853080838111315237317929786755828271263288801 : Int) * 109179339125869031348451209221269919520818381236643262211569180508360015625 * 4779474553532943095232025 := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogP3 * (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (730687147783916132294342785004549513853080838111315237317929786755828271263288801) (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (730687147783916132294342785004549513853080838111315237317929786755828271263288801 : Int) * 521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 = (730687147783916132294342785004549513853080838111315237317929786755828271263288801 : Int) * 521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 := rfl
  have hBridge19 : (q11EdgeS000G033082P06LogP3 * (q11EdgeS000G033082P06LogY ^ 2)) = q11EdgeS000G033082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 3 q11EdgeS000G033082P06LogP3 q11EdgeS000G033082P06LogP4 q11EdgeS000G033082P06LogP3_exact hBridge19
theorem q11EdgeS000G033082P06LogP5_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P06LogP5 := by
  have hBridge1 : q11EdgeS000G033082P06LogP5 = N3.frac (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249) (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625) := rfl
  have hBridge2 : q11EdgeS000G033082P06LogP4 = N3.frac (730687147783916132294342785004549513853080838111315237317929786755828271263288801) (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625) := rfl
  have hBridge3 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt4 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge8 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge10 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge9.trans hBridge8
  have hInt11 : (521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (730687147783916132294342785004549513853080838111315237317929786755828271263288801 : Int) * (164411755727579969049 : Int) * (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 : Int) = (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249 : Int) * 521819873123634674269809402727313899591609929414580160985065872919132675223748289833888092000390625 * 4779474553532943095232025 := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogP4 * (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249) (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249 : Int) * 2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 = (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249 : Int) * 2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 := rfl
  have hBridge19 : (q11EdgeS000G033082P06LogP4 * (q11EdgeS000G033082P06LogY ^ 2)) = q11EdgeS000G033082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 4 q11EdgeS000G033082P06LogP4 q11EdgeS000G033082P06LogP5 q11EdgeS000G033082P06LogP4_exact hBridge19
theorem q11EdgeS000G033082P06LogP6_exact : (q11EdgeS000G033082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P06LogP6 := by
  have hBridge1 : q11EdgeS000G033082P06LogP6 = N3.frac (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201) (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625) := rfl
  have hBridge2 : q11EdgeS000G033082P06LogP5 = N3.frac (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249) (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625) := rfl
  have hBridge3 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hInt4 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge8 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge10 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge9.trans hBridge8
  have hInt11 : (2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120133556854731344452448862328915381428388429364164776452008049191762926577574082570358596961528320249 : Int) * (164411755727579969049 : Int) * (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 : Int) = (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201 : Int) * 2494024805122200846877090333511506004588345387291788905974446935639123665007677694351772722819409410830306430442875009765625 * 4779474553532943095232025 := rfl
  have hBridge15 : (q11EdgeS000G033082P06LogP5 * (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201) (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201 : Int) * 11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 = (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201 : Int) * 11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 := rfl
  have hBridge19 : (q11EdgeS000G033082P06LogP5 * (q11EdgeS000G033082P06LogY ^ 2)) = q11EdgeS000G033082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06LogY ^ 2) 5 q11EdgeS000G033082P06LogP5 q11EdgeS000G033082P06LogP6 q11EdgeS000G033082P06LogP5_exact hBridge19
def q11EdgeS000G033082P06LogPositive : QI := ⟨((749225717815 : Rat) / 1099511627776), ((749225717817 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G033082P06LogPositive_exact : logPos q11EdgeS000G033082P06LogArgument q11EdgeS000G033082P06LogK = q11EdgeS000G033082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P06LogArgument q11EdgeS000G033082P06LogK q11EdgeS000G033082P06LogDown q11EdgeS000G033082P06LogUp q11EdgeS000G033082P06LogY q11EdgeS000G033082P06LogH0 q11EdgeS000G033082P06LogP6 q11EdgeS000G033082P06LogPositive
    q11EdgeS000G033082P06LogDown_exact q11EdgeS000G033082P06LogUp_exact q11EdgeS000G033082P06LogY_exact q11EdgeS000G033082P06LogH0_exact q11EdgeS000G033082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06LogDown = N3.frac (1086689313019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P06LogUp = N3.frac (271672328255) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G033082P06LogY = N3.frac (-12822314757) (2186200940795) := rfl
  have hBridge7 : q11EdgeS000G033082P06LogH0 = N3.frac (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724) (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875) := rfl
  have hBridge8 : q11EdgeS000G033082P06LogP6 = N3.frac (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201) (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086689313019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086689313018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186200940795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186200940794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12822314757 : Int) * 1 < (0 : Int) * 2186200940795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12822314756 rfl
  have hBridge16 : q11EdgeS000G033082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082P06LogY) = N3.frac (12822314757) (2186200940795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12822314757) (2186200940795))
  have hInt18 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12822314757 : Int) * (27434587438349339039946823413315945278616645100788095308046607859130991689633696110980090963520700429104729295768746109242724 : Int) * (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) = (-351774915362953557693106366347834155449410685021666946798288480795927491938034505568273530094753825787085802747625810895929314040078068 : Int) * 2186200940795 * 27434272856344209315647993668626566050471799260209677965718916292030360315084454637869499951013503519133370734871625107421875 := rfl
  have hBridge22 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0) = N3.frac (-351774915362953557693106366347834155449410685021666946798288480795927491938034505568273530094753825787085802747625810895929314040078068) (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-351774915362953557693106366347834155449410685021666946798288480795927491938034505568273530094753825787085802747625810895929314040078068 : Int) * (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) = (-703549830725907115386212732695668310898821370043333893596576961591854983876069011136547060189507651574171605495251621791858628080156136 : Int) * 1 * 59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) = N3.frac (-703549830725907115386212732695668310898821370043333893596576961591854983876069011136547060189507651574171605495251621791858628080156136) (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26059795249043175216872964743259425166140235199606485748811484137811396594290526316736238370802832745651505931694285781899164541871455534169531302032811279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12822314757 : Int) * (19751369004285429973048344889173266212663263770862747852386047442432094767396838142964578399828616956439967685504379973201 : Int) * (26059795249043175216872964743259425166140235199606485748811484137811396594290526316736238370802832745651505931694285781899164541871455534169531302032811279296875 : Int) = (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * 2186200940795 * 11920128091961516302231376445655302340069559131765438834299449283259083409825793509138612176718593884220095428986189126720961059566780486250244140625 := rfl
  have hBridge32 : ((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) = N3.frac (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157) (26059795249043175216872964743259425166140235199606485748811484137811396594290526316736238370802832745651505931694285781899164541871455534169531302032811279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186200940795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12822314757 : Int) * (-12822314757 : Int) * (4779474553532943095232025 : Int) = (164411755727579969049 : Int) * 2186200940795 * 2186200940795 := rfl
  have hBridge37 : (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) = N3.frac (164411755727579969049) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082P06LogY ^ 2) = (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogY) := pow_two q11EdgeS000G033082P06LogY
  have hBridge39 : (q11EdgeS000G033082P06LogY ^ 2) = N3.frac (164411755727579969049) (4779474553532943095232025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4779474553532943095232025 - (164411755727579969049 : Int) * 1) * (4779474553532943095232025 : Int) = (4779310141777215515262976 : Int) * 1 * 4779474553532943095232025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2)) = N3.frac (4779310141777215515262976) (4779474553532943095232025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26059795249043175216872964743259425166140235199606485748811484137811396594290526316736238370802832745651505931694285781899164541871455534169531302032811279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4779474553532943095232025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26058898803912479972163657406244707236662054551851898851512010505438472961645972635342315783210344036186493947147372986576692474786902529735362661580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4779310141777215515262976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * 4779474553532943095232025 * (26058898803912479972163657406244707236662054551851898851512010505438472961645972635342315783210344036186493947147372986576692474786902529735362661580800000000000 : Int) = (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * 26059795249043175216872964743259425166140235199606485748811484137811396594290526316736238370802832745651505931694285781899164541871455534169531302032811279296875 * (4779310141777215515262976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))) = N3.frac (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157) (26058898803912479972163657406244707236662054551851898851512010505438472961645972635342315783210344036186493947147372986576692474786902529735362661580800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26058898803912479972163657406244707236662054551851898851512010505438472961645972635342315783210344036186493947147372986576692474786902529735362661580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * (13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 : Int) = (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * 1 * 26058898803912479972163657406244707236662054551851898851512010505438472961645972635342315783210344036186493947147372986576692474786902529735362661580800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2)))) = N3.frac (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157) (13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G033082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G033082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G033082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271672328255 : Int) * 1099511627776 - (1086689313019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G033082P06LogUp - q11EdgeS000G033082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086689313019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086689313019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086689313019 : Int) = (1 : Int) * 1099511627776 * (1086689313019 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082P06LogUp - q11EdgeS000G033082P06LogDown) / q11EdgeS000G033082P06LogDown) = N3.frac (1) (1086689313019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28664788684303727969380023146869177960328260007037088736663211555982320257810569898876547361531378439805143341862110285234361722265592782708898927738880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-703549830725907115386212732695668310898821370043333893596576961591854983876069011136547060189507651574171605495251621791858628080156136 : Int) * 13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 - (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * 59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625) * (28664788684303727969380023146869177960328260007037088736663211555982320257810569898876547361531378439805143341862110285234361722265592782708898927738880000000000 : Int) = (-336248284123397111219019909333944767316973589255057682968448082800753124794366165129370945259725803148623087883761787819719497620623522301683382210688701021819 : Int) * 59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 * 13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) = N3.frac (-336248284123397111219019909333944767316973589255057682968448082800753124794366165129370945259725803148623087883761787819719497620623522301683382210688701021819) (28664788684303727969380023146869177960328260007037088736663211555982320257810569898876547361531378439805143341862110285234361722265592782708898927738880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28664788684303727969380023146869177960328260007037088736663211555982320257810569898876547361531378439805143341862110285234361722265592782708898927738880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-336248284123397111219019909333944767316973589255057682968448082800753124794366165129370945259725803148623087883761787819719497620623522301683382210688701021819 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28664788684303727969380023146869177960328260007037088736663211555982320257810569898876547361531378439805143341862110285234361722265592782708898927738880000000000) * (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 : Int) = (953743611999431453293419959583703414425536894372359620643995550147342378837859065850152333961021697116819064084714336083324742279387115575969289034345517815854867469777 : Int) * 28664788684303727969380023146869177960328260007037088736663211555982320257810569898876547361531378439805143341862110285234361722265592782708898927738880000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogK : Rat) * L2.lo)) = N3.frac (953743611999431453293419959583703414425536894372359620643995550147342378837859065850152333961021697116819064084714336083324742279387115575969289034345517815854867469777) (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-703549830725907115386212732695668310898821370043333893596576961591854983876069011136547060189507651574171605495251621791858628080156136 : Int) * 13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 + (253258270254601464983507904946871900888521667320916878409219673781999156706414960195675189344405921471460623838445946318510446827157 : Int) * 59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625) * (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 : Int) = (-1681241420616985556095099541098041890983635716638114506011058594456288942911659500644021903094647568201986315113954773521667215730983887062606092046213674911641 : Int) * 59976833128566442290220046873405602175071654996286782977618676556164626681540467359189801827341927807278418383655867323396246061962890625 * 13029449401956239986081828703122353618331027275925949425756005252719236480822986317671157891605172018093246973573686493288346237393451264867681330790400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) = N3.frac (-1681241420616985556095099541098041890983635716638114506011058594456288942911659500644021903094647568201986315113954773521667215730983887062606092046213674911641) (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086689313019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1681241420616985556095099541098041890983635716638114506011058594456288942911659500644021903094647568201986315113954773521667215730983887062606092046213674911641 : Int) * 1086689313019 + (1 : Int) * 143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000) * (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 : Int) = (-1681241420485095105251020317802263872697625290533733462982247466481417024438684663503918062220010418042547150420525629086770764621862897630132796788613674911641 : Int) * 143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 * 1086689313019 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogUp - q11EdgeS000G033082P06LogDown) / q11EdgeS000G033082P06LogDown)) = N3.frac (-1681241420485095105251020317802263872697625290533733462982247466481417024438684663503918062220010418042547150420525629086770764621862897630132796788613674911641) (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1681241420485095105251020317802263872697625290533733462982247466481417024438684663503918062220010418042547150420525629086770764621862897630132796788613674911641 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000) * (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 : Int) = (953743612000719445978843818688087971102628132375053964800847447096146422228644829716586399052502863593332257696100470870540098140623104494958116406182996273970087143983 : Int) * 143323943421518639846900115734345889801641300035185443683316057779911601289052849494382736807656892199025716709310551426171808611327963913544494638694400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogUp - q11EdgeS000G033082P06LogDown) / q11EdgeS000G033082P06LogDown)) + ((q11EdgeS000G033082P06LogK : Rat) * L2.hi)) = N3.frac (953743612000719445978843818688087971102628132375053964800847447096146422228644829716586399052502863593332257696100470870540098140623104494958116406182996273970087143983) (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749225717815 : Int) * 1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 ≤ (953743611999431453293419959583703414425536894372359620643995550147342378837859065850152333961021697116819064084714336083324742279387115575969289034345517815854867469777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1240334049757658864268966891165653720858630822429778382943680957372198700005685981156377186413903644111345925894155648751646257757169230048521815880193552667259753725952 rfl
  have hInt115 : (953743611999431453293419959583703414425536894372359620643995550147342378837859065850152333961021697116819064084714336083324742279387115575969289034345517815854867469777 : Int) * 1099511627776 < ((749225717815 : Int)+1) * 1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159313835218109102985917051552567859235522498226329465526202419384750531332720752187204227723370693769764588845205205019562810712830417544686139575806447332740246274047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogK : Rat) * L2.lo))) = N3.frac (749225717815) 1099511627776 := root129_rdn_cert (749225717815 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749225717817 : Int)-1) * 1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 < (953743612000719445978843818688087971102628132375053964800847447096146422228644829716586399052502863593332257696100470870540098140623104494958116406182996273970087143983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256849098895859729383624359152148845973966919462654012406739065668639177137761605123991475714893286625648438722890112231121744877673762021803820029793373613319214071807 rfl
  have hInt119 : (953743612000719445978843818688087971102628132375053964800847447096146422228644829716586399052502863593332257696100470870540098140623104494958116406182996273970087143983 : Int) * 1099511627776 ≤ (749225717817 : Int) * 1399647884975767967254883942718221580094153320656107848469883376756949231338406733343581414137274337881110514739360853771209068469999647593207955456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142798786079908237871259583566072734120186401193453836063144311088310054200645128219589938422381051255462076016470741540087323592325885571404135426206626386680785928192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogUp - q11EdgeS000G033082P06LogDown) / q11EdgeS000G033082P06LogDown)) + ((q11EdgeS000G033082P06LogK : Rat) * L2.hi))) = N3.frac (749225717817) 1099511627776 := root129_rup_cert (749225717817 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082P06LogPositive.lo = N3.frac (749225717815) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G033082P06LogPositive.hi = N3.frac (749225717817) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749225717815 : Int) * 1099511627776 = (749225717815 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogK : Rat) * L2.lo))) = q11EdgeS000G033082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749225717817 : Int) * 1099511627776 = (749225717817 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082P06LogY * q11EdgeS000G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P06LogY) * q11EdgeS000G033082P06LogP6) / ((1 : Rat) - (q11EdgeS000G033082P06LogY ^ 2))))) + ((q11EdgeS000G033082P06LogUp - q11EdgeS000G033082P06LogDown) / q11EdgeS000G033082P06LogDown)) + ((q11EdgeS000G033082P06LogK : Rat) * L2.hi))) = q11EdgeS000G033082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082P06LogValue : QI := ⟨((749225717815 : Rat) / 1099511627776), ((749225717817 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G033082P06LogValue_exact : logI q11EdgeS000G033082P06LogArgument = q11EdgeS000G033082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P06LogArgument q11EdgeS000G033082P06LogK q11EdgeS000G033082P06LogPositive q11EdgeS000G033082P06LogValue q11EdgeS000G033082P06LogK_exact q11EdgeS000G033082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06LogArgument = N3.frac (3092638005958527407340178954965228504412321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (3092638005958527407340178954965228504412321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3092638005958527407340178954965228504412320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P06LogPositive.lo = N3.frac (749225717815) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G033082P06LogPositive.hi = N3.frac (749225717817) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G033082P06LogValue.lo = N3.frac (749225717815) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G033082P06LogValue.hi = N3.frac (749225717817) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749225717815 : Int) * 1099511627776 = (749225717815 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G033082P06LogPositive.lo = q11EdgeS000G033082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749225717817 : Int) * 1099511627776 = (749225717817 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G033082P06LogPositive.hi = q11EdgeS000G033082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P06AtanMagnitude : Rat := ((1757050392769918481361 : Rat) / 73565774825000000000)
def q11EdgeS000G033082P06AtanReduced : Rat := ((73565774825000000000 : Rat) / 1757050392769918481361)
def q11EdgeS000G033082P06AtanRatio : Rat := ((73565774825000000000 : Rat) / 1757050392769918481361)
def q11EdgeS000G033082P06AtanDown : Rat := ((23017673585 : Rat) / 549755813888)
def q11EdgeS000G033082P06AtanUp : Rat := ((46035347171 : Rat) / 1099511627776)
def q11EdgeS000G033082P06AtanIndex : Nat := 0
theorem q11EdgeS000G033082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P06AtanArgument = q11EdgeS000G033082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P06AtanArgument = N3.frac (1757050392769918481361) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (1757050392769918481361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757050392769918481361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P06AtanMagnitude = N3.frac (1757050392769918481361) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757050392769918481361 : Int) * 73565774825000000000 = (1757050392769918481361 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082P06AtanArgument = q11EdgeS000G033082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P06AtanMagnitude = q11EdgeS000G033082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P06AtanMagnitude = N3.frac (1757050392769918481361) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (1757050392769918481361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683484617944918481360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (1757050392769918481361 : Int) = (73565774825000000000 : Int) * 1 * (1757050392769918481361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P06AtanMagnitude) = N3.frac (73565774825000000000) (1757050392769918481361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P06AtanReduced = N3.frac (73565774825000000000) (1757050392769918481361) := rfl
  have hInt14 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 1757050392769918481361 = (73565774825000000000 : Int) * 1757050392769918481361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P06AtanMagnitude) = q11EdgeS000G033082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P06AtanIndex_exact : atIdx q11EdgeS000G033082P06AtanReduced = q11EdgeS000G033082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P06AtanReduced = N3.frac (73565774825000000000) (1757050392769918481361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1757050392769918481361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757050392769918481360 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 1757050392769918481361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168524194169918481360 rfl
  have hBridge13 : q11EdgeS000G033082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P06AtanIndex]
theorem q11EdgeS000G033082P06AtanRatio_exact : (q11EdgeS000G033082P06AtanReduced - (q11EdgeS000G033082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P06AtanReduced * ((q11EdgeS000G033082P06AtanIndex : Rat) / 4)) = q11EdgeS000G033082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P06AtanReduced = N3.frac (73565774825000000000) (1757050392769918481361) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 1757050392769918481361) * (1757050392769918481361 : Int) = (73565774825000000000 : Int) * 1757050392769918481361 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P06AtanReduced - ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (1757050392769918481361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1757050392769918481361 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P06AtanReduced * ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P06AtanReduced * ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (1757050392769918481361 : Int) = (73565774825000000000 : Int) * 1757050392769918481361 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P06AtanReduced - ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P06AtanReduced * ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (1757050392769918481361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P06AtanRatio = N3.frac (73565774825000000000) (1757050392769918481361) := rfl
  have hInt35 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1757050392769918481361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 1757050392769918481361 = (73565774825000000000 : Int) * 1757050392769918481361 := rfl
  have hBridge38 : ((q11EdgeS000G033082P06AtanReduced - ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P06AtanReduced * ((q11EdgeS000G033082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P06AtanDown_exact : rdn q11EdgeS000G033082P06AtanRatio = q11EdgeS000G033082P06AtanDown := by
  have hBridge1 : q11EdgeS000G033082P06AtanRatio = N3.frac (73565774825000000000) (1757050392769918481361) := rfl
  have hInt2 : 0 < (1757050392769918481361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46035347170 : Int) * 1757050392769918481361 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90376317147190901630 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((46035347170 : Int)+1) * 1757050392769918481361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666674075622727579730 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P06AtanRatio) = N3.frac (46035347170) 1099511627776 := root129_rdn_cert (46035347170 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46035347170 : Int) * 549755813888 = (23017673585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P06AtanRatio) = q11EdgeS000G033082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P06AtanUp_exact : rup q11EdgeS000G033082P06AtanRatio = q11EdgeS000G033082P06AtanUp := by
  have hBridge1 : q11EdgeS000G033082P06AtanRatio = N3.frac (73565774825000000000) (1757050392769918481361) := rfl
  have hInt2 : 0 < (1757050392769918481361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46035347171 : Int)-1) * 1757050392769918481361 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90376317147190901629 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (46035347171 : Int) * 1757050392769918481361 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666674075622727579731 rfl
  have hBridge5 : (rup q11EdgeS000G033082P06AtanRatio) = N3.frac (46035347171) 1099511627776 := root129_rup_cert (46035347171 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P06AtanUp = N3.frac (46035347171) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46035347171 : Int) * 1099511627776 = (46035347171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P06AtanRatio) = q11EdgeS000G033082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P06AtanH0 : Rat := ((1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G033082P06AtanH1 : Rat := ((1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G033082P06AtanH2 : Rat := ((19107717870849941751073955646499779449589164288255711985431387873337489637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G033082P06AtanH3 : Rat := ((9030729344457337860346687244942451320535579098239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G033082P06AtanH4 : Rat := ((3319777684264839769671959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P06AtanP1 : Rat := ((529813297265606752225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082P06AtanP2 : Rat := ((280702129959454187274125618477512542450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082P06AtanP3 : Rat := ((148719721023297280361330434333292471775099646557637948671390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082P06AtanP4 : Rat := ((78793685763774308012175872918011932479759432865463559865825853420159942680562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082P06AtanP5 : Rat := ((41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082P06AtanP6 : Rat := ((22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082P06AtanH6_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 6 0 = q11EdgeS000G033082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P06AtanH5_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 5 1 = q11EdgeS000G033082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-529813297265606752225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH6)) = q11EdgeS000G033082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P06AtanDown ^ 2) 5 0 q11EdgeS000G033082P06AtanH6 q11EdgeS000G033082P06AtanH5 q11EdgeS000G033082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e6b507a40ae42c6 : q11EdgeS000G033082P06AtanH4 = N3.frac (3319777684264839769671959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanH4_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 4 2 = q11EdgeS000G033082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH4 = N3.frac (3319777684264839769671959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e6b507a40ae42c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-529813297265606752225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-529813297265606752225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH5) = N3.frac (-529813297265606752225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-529813297265606752225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319777684264839769671959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH5)) = N3.frac (3319777684264839769671959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319777684264839769671959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319777684264839769671959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH5)) = q11EdgeS000G033082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P06AtanDown ^ 2) 4 1 q11EdgeS000G033082P06AtanH5 q11EdgeS000G033082P06AtanH4 q11EdgeS000G033082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd37c59d052801cc : q11EdgeS000G033082P06AtanH3 = N3.frac (9030729344457337860346687244942451320535579098239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanH3_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 3 3 = q11EdgeS000G033082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH3 = N3.frac (9030729344457337860346687244942451320535579098239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd37c59d052801cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P06AtanH4 = N3.frac (3319777684264839769671959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e6b507a40ae42c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-529813297265606752225 : Int) * (3319777684264839769671959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1758862361089135148373236784221409083643358775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH4) = N3.frac (-1758862361089135148373236784221409083643358775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1758862361089135148373236784221409083643358775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030729344457337860346687244942451320535579098239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH4)) = N3.frac (9030729344457337860346687244942451320535579098239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030729344457337860346687244942451320535579098239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030729344457337860346687244942451320535579098239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH4)) = q11EdgeS000G033082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P06AtanDown ^ 2) 3 2 q11EdgeS000G033082P06AtanH4 q11EdgeS000G033082P06AtanH3 q11EdgeS000G033082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee122c08ae057c28 : q11EdgeS000G033082P06AtanH2 = N3.frac (19107717870849941751073955646499779449589164288255711985431387873337489637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanH2_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 2 4 = q11EdgeS000G033082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH2 = N3.frac (19107717870849941751073955646499779449589164288255711985431387873337489637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee122c08ae057c28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P06AtanH3 = N3.frac (9030729344457337860346687244942451320535579098239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd37c59d052801cc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-529813297265606752225 : Int) * (9030729344457337860346687244942451320535579098239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4784600490700213539037520746427020921061956520119909095825855006831775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH3) = N3.frac (-4784600490700213539037520746427020921061956520119909095825855006831775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4784600490700213539037520746427020921061956520119909095825855006831775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19107717870849941751073955646499779449589164288255711985431387873337489637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH3)) = N3.frac (19107717870849941751073955646499779449589164288255711985431387873337489637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19107717870849941751073955646499779449589164288255711985431387873337489637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19107717870849941751073955646499779449589164288255711985431387873337489637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH3)) = q11EdgeS000G033082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P06AtanDown ^ 2) 2 3 q11EdgeS000G033082P06AtanH3 q11EdgeS000G033082P06AtanH2 q11EdgeS000G033082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e335ec5cf50bbaf2 : q11EdgeS000G033082P06AtanH1 = N3.frac (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanH1_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 1 5 = q11EdgeS000G033082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH1 = N3.frac (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e335ec5cf50bbaf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P06AtanH2 = N3.frac (19107717870849941751073955646499779449589164288255711985431387873337489637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee122c08ae057c28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-529813297265606752225 : Int) * (19107717870849941751073955646499779449589164288255711985431387873337489637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2024704601675193343500498152147399485002037407163918636647874589442838245378744696563632838465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH2) = N3.frac (-2024704601675193343500498152147399485002037407163918636647874589442838245378744696563632838465) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2024704601675193343500498152147399485002037407163918636647874589442838245378744696563632838465 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH2)) = N3.frac (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH2)) = q11EdgeS000G033082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P06AtanDown ^ 2) 1 4 q11EdgeS000G033082P06AtanH2 q11EdgeS000G033082P06AtanH1 q11EdgeS000G033082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3768cc4bf862edc : q11EdgeS000G033082P06AtanH0 = N3.frac (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanH0_exact : hsum (-q11EdgeS000G033082P06AtanDown ^ 2) 0 6 = q11EdgeS000G033082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge8 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (-529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P06AtanH0 = N3.frac (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3768cc4bf862edc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P06AtanH1 = N3.frac (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e335ec5cf50bbaf2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-529813297265606752225 : Int) * (1925369847342583513817632369524284391426032121438096979245252951218888242439496126613218562795711 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1020086547276352091938172516477513179595440855360951570073367772726174216523250027009271747791601553587418014869706975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH1) = N3.frac (-1020086547276352091938172516477513179595440855360951570073367772726174216523250027009271747791601553587418014869706975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1020086547276352091938172516477513179595440855360951570073367772726174216523250027009271747791601553587418014869706975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH1)) = N3.frac (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P06AtanDown ^ 2)) * q11EdgeS000G033082P06AtanH1)) = q11EdgeS000G033082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P06AtanDown ^ 2) 0 5 q11EdgeS000G033082P06AtanH1 q11EdgeS000G033082P06AtanH0 q11EdgeS000G033082P06AtanH1_exact hBridge33
theorem q11EdgeS000G033082P06AtanP0_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32a158408841b3a0 : q11EdgeS000G033082P06AtanP1 = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanP1_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP1 = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32a158408841b3a0
  have hBridge2 : q11EdgeS000G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge10 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (529813297265606752225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06AtanP0 * (q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529813297265606752225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (529813297265606752225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P06AtanP0 * (q11EdgeS000G033082P06AtanDown ^ 2)) = q11EdgeS000G033082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06AtanDown ^ 2) 0 q11EdgeS000G033082P06AtanP0 q11EdgeS000G033082P06AtanP1 q11EdgeS000G033082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6592f7cdacd84481 : q11EdgeS000G033082P06AtanP2 = N3.frac (280702129959454187274125618477512542450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanP2_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP2 = N3.frac (280702129959454187274125618477512542450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6592f7cdacd84481
  have hBridge2 : q11EdgeS000G033082P06AtanP1 = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32a158408841b3a0
  have hBridge3 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge10 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (529813297265606752225 : Int) * (529813297265606752225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (280702129959454187274125618477512542450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06AtanP1 * (q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (280702129959454187274125618477512542450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280702129959454187274125618477512542450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (280702129959454187274125618477512542450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P06AtanP1 * (q11EdgeS000G033082P06AtanDown ^ 2)) = q11EdgeS000G033082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06AtanDown ^ 2) 1 q11EdgeS000G033082P06AtanP1 q11EdgeS000G033082P06AtanP2 q11EdgeS000G033082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b4ea2bffa7e3c994 : q11EdgeS000G033082P06AtanP3 = N3.frac (148719721023297280361330434333292471775099646557637948671390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanP3_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP3 = N3.frac (148719721023297280361330434333292471775099646557637948671390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4ea2bffa7e3c994
  have hBridge2 : q11EdgeS000G033082P06AtanP2 = N3.frac (280702129959454187274125618477512542450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6592f7cdacd84481
  have hBridge3 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge10 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280702129959454187274125618477512542450625 : Int) * (529813297265606752225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (148719721023297280361330434333292471775099646557637948671390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06AtanP2 * (q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (148719721023297280361330434333292471775099646557637948671390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148719721023297280361330434333292471775099646557637948671390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (148719721023297280361330434333292471775099646557637948671390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P06AtanP2 * (q11EdgeS000G033082P06AtanDown ^ 2)) = q11EdgeS000G033082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06AtanDown ^ 2) 2 q11EdgeS000G033082P06AtanP2 q11EdgeS000G033082P06AtanP3 q11EdgeS000G033082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27ac50b1d3c24297 : q11EdgeS000G033082P06AtanP4 = N3.frac (78793685763774308012175872918011932479759432865463559865825853420159942680562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanP4_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP4 = N3.frac (78793685763774308012175872918011932479759432865463559865825853420159942680562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27ac50b1d3c24297
  have hBridge2 : q11EdgeS000G033082P06AtanP3 = N3.frac (148719721023297280361330434333292471775099646557637948671390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4ea2bffa7e3c994
  have hBridge3 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge10 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148719721023297280361330434333292471775099646557637948671390625 : Int) * (529813297265606752225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (78793685763774308012175872918011932479759432865463559865825853420159942680562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06AtanP3 * (q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (78793685763774308012175872918011932479759432865463559865825853420159942680562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78793685763774308012175872918011932479759432865463559865825853420159942680562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (78793685763774308012175872918011932479759432865463559865825853420159942680562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P06AtanP3 * (q11EdgeS000G033082P06AtanDown ^ 2)) = q11EdgeS000G033082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06AtanDown ^ 2) 3 q11EdgeS000G033082P06AtanP3 q11EdgeS000G033082P06AtanP4 q11EdgeS000G033082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48b643c4ec5e7bed : q11EdgeS000G033082P06AtanP5 = N3.frac (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanP5_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP5 = N3.frac (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48b643c4ec5e7bed
  have hBridge2 : q11EdgeS000G033082P06AtanP4 = N3.frac (78793685763774308012175872918011932479759432865463559865825853420159942680562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27ac50b1d3c24297
  have hBridge3 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge10 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78793685763774308012175872918011932479759432865463559865825853420159942680562890625 : Int) * (529813297265606752225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06AtanP4 * (q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P06AtanP4 * (q11EdgeS000G033082P06AtanDown ^ 2)) = q11EdgeS000G033082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06AtanDown ^ 2) 4 q11EdgeS000G033082P06AtanP4 q11EdgeS000G033082P06AtanP5 q11EdgeS000G033082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62a799da7bef8d0b : q11EdgeS000G033082P06AtanP6 = N3.frac (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanP6_exact : (q11EdgeS000G033082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P06AtanP6 = N3.frac (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62a799da7bef8d0b
  have hBridge2 : q11EdgeS000G033082P06AtanP5 = N3.frac (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48b643c4ec5e7bed
  have hBridge3 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23017673585 : Int) * (23017673585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (529813297265606752225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P06AtanDown ^ 2) = (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanDown) := pow_two q11EdgeS000G033082P06AtanDown
  have hBridge10 : (q11EdgeS000G033082P06AtanDown ^ 2) = N3.frac (529813297265606752225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41745942458215364263377727883555741993700213983046299598573774533422527193287633613308110638764150390625 : Int) * (529813297265606752225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P06AtanP5 * (q11EdgeS000G033082P06AtanDown ^ 2)) = N3.frac (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P06AtanP5 * (q11EdgeS000G033082P06AtanDown ^ 2)) = q11EdgeS000G033082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P06AtanDown ^ 2) 5 q11EdgeS000G033082P06AtanP5 q11EdgeS000G033082P06AtanP6 q11EdgeS000G033082P06AtanP5_exact hBridge19
def q11EdgeS000G033082P06AtanSeries : QI := ⟨((157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Rat) / (9009 * 2 ^ 507)), ((157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G033082P06AtanShifted : QI := ⟨((157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Rat) / (9009 * 2 ^ 507)), ((157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G033082P06AtanPositive : QI := ⟨((550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G033082P06AtanValue : QI := ⟨((52534385963 : Rat) / 34359738368), ((840550175409 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2829cb704c1146bf : q11EdgeS000G033082P06AtanSeries.lo = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_853baf996b3cd704 : q11EdgeS000G033082P06AtanSeries.hi = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanSeries_exact : atser q11EdgeS000G033082P06AtanRatio = q11EdgeS000G033082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P06AtanRatio q11EdgeS000G033082P06AtanDown q11EdgeS000G033082P06AtanUp q11EdgeS000G033082P06AtanH0 q11EdgeS000G033082P06AtanP6 q11EdgeS000G033082P06AtanSeries
    q11EdgeS000G033082P06AtanDown_exact q11EdgeS000G033082P06AtanUp_exact q11EdgeS000G033082P06AtanH0_exact q11EdgeS000G033082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06AtanDown = N3.frac (23017673585) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P06AtanUp = N3.frac (46035347171) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P06AtanH0 = N3.frac (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3768cc4bf862edc
  have hBridge7 : q11EdgeS000G033082P06AtanP6 = N3.frac (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62a799da7bef8d0b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23017673585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23017673585 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (23017673585 : Int) * (1746537692275211589931061814005092046303301155268322539046769341292380077792921035010436265188864176947468146611218196257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (40201234504689996363842053487227190249689091899919651294276953746653466678394363607550579020563774001876503490881944340656094771345 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanH0) = N3.frac (40201234504689996363842053487227190249689091899919651294276953746653466678394363607550579020563774001876503490881944340656094771345) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23017673585 : Int) * (22117555421247371071334446037946587560514727215660022340294606831468727322229649595455666358650919328873985313640371337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) = N3.frac (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) / (13 : Rat)) = N3.frac (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((40201234504689996363842053487227190249689091899919651294276953746653466678394363607550579020563774001876503490881944340656094771345 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanH0) - ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) / (13 : Rat))) = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((40201234504689996363842053487227190249689091899919651294276953746653466678394363607550579020563774001876503490881944340656094771345 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (509094671184419160859348029268251076132549425635378294562709052782658271638453188797125827582092402072188659547457915533756148681640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (157951008712582360891221071099992698702509412759383122796345312842944368163420229001186418771316159049052499091440617563145605325017972739471888487284764965 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanH0) + ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) / (13 : Rat))) = N3.frac (157951008712582360891221071099992698702509412759383122796345312842944368163420229001186418771316159049052499091440617563145605325017972739471888487284764965) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46035347171 : Int) * 549755813888 - (23017673585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082P06AtanUp - q11EdgeS000G033082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((157951008712582360891221071099992698702509412759383122796345312842944368163420229001186418771316159049052499091440617563145605325017972739471888487284764965 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanH0) + ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P06AtanUp - q11EdgeS000G033082P06AtanDown)) = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P06AtanSeries.lo = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2829cb704c1146bf
  have hBridge52 : q11EdgeS000G033082P06AtanSeries.hi = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_853baf996b3cd704
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanH0) - ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) / (13 : Rat))) = q11EdgeS000G033082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanH0) + ((q11EdgeS000G033082P06AtanDown * q11EdgeS000G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P06AtanUp - q11EdgeS000G033082P06AtanDown)) = q11EdgeS000G033082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c71b933a0468d5d : q11EdgeS000G033082P06AtanShifted.lo = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_889d6e86a75f73c5 : q11EdgeS000G033082P06AtanShifted.hi = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanShifted_exact : atanS q11EdgeS000G033082P06AtanReduced = q11EdgeS000G033082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P06AtanReduced q11EdgeS000G033082P06AtanRatio q11EdgeS000G033082P06AtanIndex q11EdgeS000G033082P06AtanSeries q11EdgeS000G033082P06AtanShifted
    q11EdgeS000G033082P06AtanIndex_exact q11EdgeS000G033082P06AtanRatio_exact q11EdgeS000G033082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06AtanSeries.lo = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2829cb704c1146bf
  have hBridge5 : q11EdgeS000G033082P06AtanSeries.hi = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_853baf996b3cd704
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P06AtanSeries.lo) = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P06AtanSeries.hi) = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P06AtanShifted.lo = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c71b933a0468d5d
  have hBridge17 : q11EdgeS000G033082P06AtanShifted.hi = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_889d6e86a75f73c5
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P06AtanSeries.lo) = q11EdgeS000G033082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P06AtanSeries.hi) = q11EdgeS000G033082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9602afe9724cb591 : q11EdgeS000G033082P06AtanPositive.lo = N3.frac (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0c5f0fa587a95c0 : q11EdgeS000G033082P06AtanPositive.hi = N3.frac (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P06AtanPositive_exact : atanP q11EdgeS000G033082P06AtanMagnitude = q11EdgeS000G033082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P06AtanMagnitude q11EdgeS000G033082P06AtanReduced q11EdgeS000G033082P06AtanShifted q11EdgeS000G033082P06AtanPositive
    q11EdgeS000G033082P06AtanReduced_exact q11EdgeS000G033082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06AtanMagnitude = N3.frac (1757050392769918481361) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (1757050392769918481361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683484617944918481360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P06AtanShifted.lo = N3.frac (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c71b933a0468d5d
  have hBridge24 : q11EdgeS000G033082P06AtanShifted.hi = N3.frac (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_889d6e86a75f73c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (157951008716015445936362278865192504542744597726239704909049014637144825322754332272063770879673561109904427700837453601045111216822793395342824542256001317 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P06AtanShifted.hi) = N3.frac (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (157951008712582360185615856838387741751453044193587131276631808912310051899505481844422054280420039376236102062660548291092123192241301809685866414530858715 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P06AtanShifted.lo) = N3.frac (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P06AtanPositive.lo = N3.frac (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9602afe9724cb591
  have hBridge46 : q11EdgeS000G033082P06AtanPositive.hi = N3.frac (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0c5f0fa587a95c0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P06AtanShifted.hi) = q11EdgeS000G033082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P06AtanShifted.lo) = q11EdgeS000G033082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P06AtanValue_exact : atanI q11EdgeS000G033082P06AtanArgument = q11EdgeS000G033082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P06AtanArgument q11EdgeS000G033082P06AtanMagnitude q11EdgeS000G033082P06AtanPositive q11EdgeS000G033082P06AtanValue
    q11EdgeS000G033082P06AtanMagnitude_exact q11EdgeS000G033082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06AtanArgument = N3.frac (1757050392769918481361) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (1757050392769918481361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757050392769918481361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P06AtanPositive.lo = N3.frac (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9602afe9724cb591
  have hBridge10 : q11EdgeS000G033082P06AtanPositive.hi = N3.frac (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0c5f0fa587a95c0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681100350816 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191281003378060612221733930474215069757468302952218881625198273373361702379559502265349390569490851437961501928914834557481621748685099270653728703867985742201263275114496 rfl
  have hInt13 : (550399825455653359235450524317583990138167400611909245863935781573395268072941712455343184636258850180691226935826581818387371820532667448890279873301451147435392327444971 : Int) * 1099511627776 < ((1681100350816 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168704055051338095138481230398829861423192441588820799630355583257229964756789534171947731766496337914728172598736394443031540656367165207098184199607214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P06AtanPositive.lo) = N3.frac (1681100350816) 1099511627776 := root129_rdn_cert (1681100350816 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681100350818 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191281079345168715023135077978005559847854751149900555189792384311939775566376401561281816728111958209979904375484841661751905037621711043116040515307327210190240871350271 rfl
  have hInt17 : (550399825455980763807901162769941093651860142211853672564556607509543724137534077001752379677649434944717114330322155860048375356037658249812584276303917994459466833368597 : Int) * 1099511627776 ≤ (1681100350818 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168703979084229992337080082895039371332805993391139126065761472318651891569972634876015305607875231142709770152166387338761257367430553434635872388167872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G033082P06AtanPositive.hi) = N3.frac (1681100350818) 1099511627776 := root129_rup_cert (1681100350818 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P06AtanValue.lo = N3.frac (52534385963) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G033082P06AtanValue.hi = N3.frac (840550175409) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681100350816 : Int) * 34359738368 = (52534385963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P06AtanPositive.lo) = q11EdgeS000G033082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681100350818 : Int) * 549755813888 = (840550175409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P06AtanPositive.hi) = q11EdgeS000G033082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P06 : EV := ⟨⟨((-919402525025 : Rat) / 1099511627776), ((-919402525023 : Rat) / 1099511627776)⟩, ⟨((749225717815 : Rat) / 2199023255552), ((749225717817 : Rat) / 2199023255552)⟩, ⟨((52534385963 : Rat) / 34359738368), ((840550175409 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G033082P06AtU_exact : edge q11EdgeS000G033082P06U q11EdgeS000G033082Y = q11EdgeS000G033082P06 := by
  refine q11Edge082_exact q11EdgeS000G033082P06U q11EdgeS000G033082Y q11EdgeS000G033082P06LogArgument q11EdgeS000G033082P06AtanArgument q11EdgeS000G033082P06LogValue q11EdgeS000G033082P06AtanValue q11EdgeS000G033082P06
    q11EdgeS000G033082P06LogArgument_exact q11EdgeS000G033082P06AtanArgument_exact q11EdgeS000G033082P06LogValue_exact q11EdgeS000G033082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P06U = N3.frac (1757050392769918481361) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (1757050392769918481361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757050392769918481361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P06LogValue.lo = N3.frac (749225717815) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G033082P06LogValue.hi = N3.frac (749225717817) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749225717815 : Int) * (2199023255552 : Int) = (749225717815 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) = N3.frac (749225717815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749225717817 : Int) * (2199023255552 : Int) = (749225717817 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) = N3.frac (749225717817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P06AtanValue.lo = N3.frac (52534385963) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G033082P06AtanValue.hi = N3.frac (840550175409) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749225717815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449797537737 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449797537737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757050392769918481361 : Int) * (-1449797537737 : Int) * (2750594587073967638866181488640000 : Int) = (-2547367333117656561439388128620057 : Int) * 1250825601834534445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547367333117656561439388128620057) (2750594587073967638866181488640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134306376321971076116512768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (52534385963 : Int) * (134306376321971076116512768 : Int) = (12077290026011558692109375 : Int) * 250165120366906889 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.lo) = N3.frac (12077290026011558692109375) (134306376321971076116512768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134306376321971076116512768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547367333117656561439388128620057 : Int) * 134306376321971076116512768 + (12077290026011558692109375 : Int) * 2750594587073967638866181488640000) * (2750594587073967638866181488640000 : Int) = (-2300024433384939839424988128620057 : Int) * 2750594587073967638866181488640000 * 134306376321971076116512768 := rfl
  have hBridge57 : ((q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.lo)) = N3.frac (-2300024433384939839424988128620057) (2750594587073967638866181488640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749225717817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449797537735 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449797537735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757050392769918481361 : Int) * (-1449797537735 : Int) * (550118917414793527773236297728000 : Int) = (-509473466622828492130769658331467 : Int) * 1250825601834534445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) - (1 : Rat))) = N3.frac (-509473466622828492130769658331467) (550118917414793527773236297728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (840550175409 : Int) * (2148902021151537217864204288 : Int) = (193236640416414832120078125 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.hi) = N3.frac (193236640416414832120078125) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-509473466622828492130769658331467 : Int) * 2148902021151537217864204288 + (193236640416414832120078125 : Int) * 550118917414793527773236297728000) * (550118917414793527773236297728000 : Int) = (-460004886676226295108029658331467 : Int) * 550118917414793527773236297728000 * 2148902021151537217864204288 := rfl
  have hBridge77 : ((q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.hi)) = N3.frac (-460004886676226295108029658331467) (550118917414793527773236297728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750594587073967638866181488640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-919402525025 : Int) * 2750594587073967638866181488640000 ≤ (-2300024433384939839424988128620057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255793168703831587014428504096768 rfl
  have hInt80 : (-2300024433384939839424988128620057 : Int) * 1099511627776 < ((-919402525025 : Int)+1) * 2750594587073967638866181488640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2494801418370136051851752984543231 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.lo))) = N3.frac (-919402525025) 1099511627776 := root129_rdn_cert (-919402525025 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550118917414793527773236297728000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-919402525023 : Int)-1) * 550118917414793527773236297728000 < (-460004886676226295108029658331467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338507791162688819216233013444607 rfl
  have hInt84 : (-460004886676226295108029658331467 : Int) * 1099511627776 ≤ (-919402525023 : Int) * 550118917414793527773236297728000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211611126252104708557003284283392 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.hi))) = N3.frac (-919402525023) 1099511627776 := root129_rup_cert (-919402525023 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P06.g.lo = N3.frac (-919402525025) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-919402525025 : Int) * 1099511627776 = (-919402525025 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.lo))) = q11EdgeS000G033082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P06.g.hi = N3.frac (-919402525023) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-919402525023 : Int) * 1099511627776 = (-919402525023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P06AtanValue.hi))) = q11EdgeS000G033082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P06.l.lo = N3.frac (749225717815) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749225717815 : Int) * 2199023255552 = (749225717815 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.lo) = q11EdgeS000G033082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P06.l.hi = N3.frac (749225717817) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749225717817 : Int) * 2199023255552 = (749225717817 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P06LogValue.hi) = q11EdgeS000G033082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P06.a.lo = N3.frac (52534385963) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52534385963 : Int) * 34359738368 = (52534385963 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G033082P06AtanValue.lo = q11EdgeS000G033082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P06.a.hi = N3.frac (840550175409) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (840550175409 : Int) * 549755813888 = (840550175409 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G033082P06AtanValue.hi = q11EdgeS000G033082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P06_exact : edge (q11EdgeS000G033082X - pinnedEdge 6) q11EdgeS000G033082Y = q11EdgeS000G033082P06 := by
  rw [q11EdgeS000G033082P06U_exact]
  exact q11EdgeS000G033082P06AtU_exact

end Li2Lean.P0.Q11Data
end
