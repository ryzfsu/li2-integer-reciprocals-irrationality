/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082F02U : Rat := ((6133270002279022003181 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082F02LogArgument : Rat := ((37617754133337319006174430030983137974118761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082F02AtanArgument : Rat := ((6133270002279022003181 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082F02U_exact : q11EdgeS000G012082X + frequencyEdge 2 = q11EdgeS000G012082F02U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 2 + (5 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (6133270002279022003181 : Int) * 1250114904365912845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G012082X + frequencyEdge 2) = N3.frac (6133270002279022003181) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082F02U = N3.frac (6133270002279022003181) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133270002279022003181 : Int) * 1250114904365912845000 = (6133270002279022003181 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X + frequencyEdge 2) = q11EdgeS000G012082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082F02LogArgument_exact : q11EdgeS000G012082F02U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082F02LogArgument := by
  have hBridge1 : q11EdgeS000G012082F02U = N3.frac (6133270002279022003181) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133270002279022003181 : Int) * (6133270002279022003181 : Int) * (1562787274117795418332975970135994025000000 : Int) = (37617000920855714568093805030983137974118761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082F02U * q11EdgeS000G012082F02U) = N3.frac (37617000920855714568093805030983137974118761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02U ^ 2) = (q11EdgeS000G012082F02U * q11EdgeS000G012082F02U) := pow_two q11EdgeS000G012082F02U
  have hBridge8 : (q11EdgeS000G012082F02U ^ 2) = N3.frac (37617000920855714568093805030983137974118761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37617000920855714568093805030983137974118761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (37617754133337319006174430030983137974118761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082F02U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (37617754133337319006174430030983137974118761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082F02LogArgument = N3.frac (37617754133337319006174430030983137974118761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37617754133337319006174430030983137974118761 : Int) * 1562787274117795418332975970135994025000000 = (37617754133337319006174430030983137974118761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082F02U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082F02AtanArgument_exact : q11EdgeS000G012082F02U / q11EdgeS000G012082Y = q11EdgeS000G012082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G012082F02U = N3.frac (6133270002279022003181) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133270002279022003181 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (6133270002279022003181 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082F02U / q11EdgeS000G012082Y) = N3.frac (6133270002279022003181) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082F02AtanArgument = N3.frac (6133270002279022003181) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133270002279022003181 : Int) * 27444716825000000000 = (6133270002279022003181 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082F02U / q11EdgeS000G012082Y) = q11EdgeS000G012082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082F02LogK : Int := 5
def q11EdgeS000G012082F02LogDown : Rat := ((827071100091 : Rat) / 1099511627776)
def q11EdgeS000G012082F02LogUp : Rat := ((206767775023 : Rat) / 274877906944)
def q11EdgeS000G012082F02LogY : Rat := ((-272440527685 : Rat) / 1926582727867)
theorem q11EdgeS000G012082F02LogK_exact : logRed q11EdgeS000G012082F02LogArgument = q11EdgeS000G012082F02LogK := by
  have hBridge1 : q11EdgeS000G012082F02LogArgument = N3.frac (37617754133337319006174430030983137974118761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-719536394734452487898936605177209197397159 : Int) * 37617754133337319006174430030983137974118761 + (17319915279184936688911904307697561224109438 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082F02LogArgument.num = (37617754133337319006174430030983137974118761 : Int) ∧ q11EdgeS000G012082F02LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (-719536394734452487898936605177209197397159) (17319915279184936688911904307697561224109438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37617754133337319006174430030983137974118761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37617754133337319006174430030983137974118761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37617754133337319006174430030983137974118761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25004596385884726693327615522175904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37617754133337319006174430030983137974118761 : Int) * 1 * (25004596385884726693327615522175904400000000 : Int) = (37617754133337319006174430030983137974118761 : Int) * 1562787274117795418332975970135994025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082F02LogArgument / pow2z (4 : Int)) = N3.frac (37617754133337319006174430030983137974118761) (25004596385884726693327615522175904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25004596385884726693327615522175904400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25004596385884726693327615522175904399999999 rfl
  have hInt41 : (4 : Int) * 25004596385884726693327615522175904400000000 < (37617754133337319006174430030983137974118761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12834876856473050245212828004245796322356282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G012082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37617754133337319006174430030983137974118761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G012082F02LogDown_exact : rdn (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK) = q11EdgeS000G012082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogArgument = N3.frac (37617754133337319006174430030983137974118761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50009192771769453386655231044351808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37617754133337319006174430030983137974118761 : Int) * 1 * (50009192771769453386655231044351808800000000 : Int) = (37617754133337319006174430030983137974118761 : Int) * 1562787274117795418332975970135994025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK) = N3.frac (37617754133337319006174430030983137974118761) (50009192771769453386655231044351808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50009192771769453386655231044351808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827071100091 : Int) * 50009192771769453386655231044351808800000000 ≤ (37617754133337319006174430030983137974118761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12820466635942639163462831290023265450305536 rfl
  have hInt18 : (37617754133337319006174430030983137974118761 : Int) * 1099511627776 < ((827071100091 : Int)+1) * 50009192771769453386655231044351808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37188726135826814223192399754328543349694463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK)) = N3.frac (827071100091) 1099511627776 := root129_rdn_cert (827071100091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F02LogDown = N3.frac (827071100091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827071100091 : Int) * 1099511627776 = (827071100091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK)) = q11EdgeS000G012082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F02LogUp_exact : rup (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK) = q11EdgeS000G012082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogArgument = N3.frac (37617754133337319006174430030983137974118761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50009192771769453386655231044351808800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37617754133337319006174430030983137974118761 : Int) * 1 * (50009192771769453386655231044351808800000000 : Int) = (37617754133337319006174430030983137974118761 : Int) * 1562787274117795418332975970135994025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK) = N3.frac (37617754133337319006174430030983137974118761) (50009192771769453386655231044351808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50009192771769453386655231044351808800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827071100092 : Int)-1) * 50009192771769453386655231044351808800000000 < (37617754133337319006174430030983137974118761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12820466635942639163462831290023265450305535 rfl
  have hInt18 : (37617754133337319006174430030983137974118761 : Int) * 1099511627776 ≤ (827071100092 : Int) * 50009192771769453386655231044351808800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37188726135826814223192399754328543349694464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK)) = N3.frac (827071100092) 1099511627776 := root129_rup_cert (827071100092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F02LogUp = N3.frac (206767775023) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827071100092 : Int) * 274877906944 = (206767775023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082F02LogArgument / pow2z q11EdgeS000G012082F02LogK)) = q11EdgeS000G012082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F02LogY_exact : logCoordinate q11EdgeS000G012082F02LogDown = q11EdgeS000G012082F02LogY := by
  have hBridge1 : q11EdgeS000G012082F02LogDown = N3.frac (827071100091) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827071100091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272440527685 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082F02LogDown - (1 : Rat)) = N3.frac (-272440527685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827071100091 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926582727867 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082F02LogDown + (1 : Rat)) = N3.frac (1926582727867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272440527685 : Int) * 1099511627776 * (1926582727867 : Int) = (-272440527685 : Int) * 1099511627776 * (1926582727867 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082F02LogDown - (1 : Rat)) / (q11EdgeS000G012082F02LogDown + (1 : Rat))) = N3.frac (-272440527685) (1926582727867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082F02LogDown = ((q11EdgeS000G012082F02LogDown - (1 : Rat)) / (q11EdgeS000G012082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082F02LogDown = N3.frac (-272440527685) (1926582727867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt23 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272440527685 : Int) * 1926582727867 = (-272440527685 : Int) * 1926582727867 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082F02LogDown = q11EdgeS000G012082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082F02LogH0 : Rat := ((70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876 : Rat) / 69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451)
def q11EdgeS000G012082F02LogH1 : Rat := ((6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073 : Rat) / 18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259)
def q11EdgeS000G012082F02LogH2 : Rat := ((5135908472519257251387692673973921375099166009019914069394201843203446596256 : Rat) / 25312274618914686827797490700590132644919468561428780402287439750776893735655)
def q11EdgeS000G012082F02LogH3 : Rat := ((197924407098088062433542327076810692865880755249097 : Rat) / 1363910410778535783433359922780335959737487041715379)
def q11EdgeS000G012082F02LogH4 : Rat := ((41496945650597492025199604 : Rat) / 367460379724229646858599211)
def q11EdgeS000G012082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F02LogP1 : Rat := ((74223841125281251459225 : Rat) / 3711721007315450978369689)
def q11EdgeS000G012082F02LogP2 : Rat := ((5509178591390992392876460733639566191837600625 : Rat) / 13776872836146826095286463866468039997348353956721)
def q11EdgeS000G012082F02LogP3 : Rat := ((408912396498205776642905849878981483113364882627851004585004022015625 : Rat) / 51135908321039771369287860001192187161453471841270263438964524749044229769)
def q11EdgeS000G012082F02LogP4 : Rat := ((30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625 : Rat) / 189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841)
def q11EdgeS000G012082F02LogP5 : Rat := ((2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625 : Rat) / 704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449)
def q11EdgeS000G012082F02LogP6 : Rat := ((167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625 : Rat) / 2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361)
theorem q11EdgeS000G012082F02LogH6_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 6 0 = q11EdgeS000G012082F02LogH6 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082F02LogH5_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 5 1 = q11EdgeS000G012082F02LogH5 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74223841125281251459225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711721007315450978369689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH6)) = q11EdgeS000G012082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 5 0 q11EdgeS000G012082F02LogH6 q11EdgeS000G012082F02LogH5 q11EdgeS000G012082F02LogH6_exact hBridge32
theorem q11EdgeS000G012082F02LogH4_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 4 2 = q11EdgeS000G012082F02LogH4 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH4 = N3.frac (41496945650597492025199604) (367460379724229646858599211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40828931080469960762066579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74223841125281251459225 : Int) * (1 : Int) * (40828931080469960762066579 : Int) = (74223841125281251459225 : Int) * 3711721007315450978369689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH5) = N3.frac (74223841125281251459225) (40828931080469960762066579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40828931080469960762066579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367460379724229646858599211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40828931080469960762066579 + (74223841125281251459225 : Int) * 9) * (367460379724229646858599211 : Int) = (41496945650597492025199604 : Int) * 9 * 40828931080469960762066579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH5)) = N3.frac (41496945650597492025199604) (367460379724229646858599211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367460379724229646858599211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367460379724229646858599211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41496945650597492025199604 : Int) * 367460379724229646858599211 = (41496945650597492025199604 : Int) * 367460379724229646858599211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH5)) = q11EdgeS000G012082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 4 1 q11EdgeS000G012082F02LogH5 q11EdgeS000G012082F02LogH4 q11EdgeS000G012082F02LogH5_exact hBridge32
theorem q11EdgeS000G012082F02LogH3_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 3 3 = q11EdgeS000G012082F02LogH3 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH3 = N3.frac (197924407098088062433542327076810692865880755249097) (1363910410778535783433359922780335959737487041715379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F02LogH4 = N3.frac (41496945650597492025199604) (367460379724229646858599211) := rfl
  have hInt19 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367460379724229646858599211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1363910410778535783433359922780335959737487041715379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74223841125281251459225 : Int) * (41496945650597492025199604 : Int) * (1363910410778535783433359922780335959737487041715379 : Int) = (3080062701154379085919480965334127189096892146900 : Int) * 3711721007315450978369689 * 367460379724229646858599211 := rfl
  have hBridge23 : ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH4) = N3.frac (3080062701154379085919480965334127189096892146900) (1363910410778535783433359922780335959737487041715379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363910410778535783433359922780335959737487041715379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1363910410778535783433359922780335959737487041715379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1363910410778535783433359922780335959737487041715379 + (3080062701154379085919480965334127189096892146900 : Int) * 7) * (1363910410778535783433359922780335959737487041715379 : Int) = (197924407098088062433542327076810692865880755249097 : Int) * 7 * 1363910410778535783433359922780335959737487041715379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH4)) = N3.frac (197924407098088062433542327076810692865880755249097) (1363910410778535783433359922780335959737487041715379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1363910410778535783433359922780335959737487041715379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1363910410778535783433359922780335959737487041715379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197924407098088062433542327076810692865880755249097 : Int) * 1363910410778535783433359922780335959737487041715379 = (197924407098088062433542327076810692865880755249097 : Int) * 1363910410778535783433359922780335959737487041715379 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH4)) = q11EdgeS000G012082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 3 2 q11EdgeS000G012082F02LogH4 q11EdgeS000G012082F02LogH3 q11EdgeS000G012082F02LogH4_exact hBridge32
theorem q11EdgeS000G012082F02LogH2_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 2 4 = q11EdgeS000G012082F02LogH2 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH2 = N3.frac (5135908472519257251387692673973921375099166009019914069394201843203446596256) (25312274618914686827797490700590132644919468561428780402287439750776893735655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F02LogH3 = N3.frac (197924407098088062433542327076810692865880755249097) (1363910410778535783433359922780335959737487041715379) := rfl
  have hInt19 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1363910410778535783433359922780335959737487041715379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5062454923782937365559498140118026528983893712285756080457487950155378747131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74223841125281251459225 : Int) * (197924407098088062433542327076810692865880755249097 : Int) * (5062454923782937365559498140118026528983893712285756080457487950155378747131 : Int) = (14690709747263977165638906771178969223054459346831597787342778609613569825 : Int) * 3711721007315450978369689 * 1363910410778535783433359922780335959737487041715379 := rfl
  have hBridge23 : ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH3) = N3.frac (14690709747263977165638906771178969223054459346831597787342778609613569825) (5062454923782937365559498140118026528983893712285756080457487950155378747131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5062454923782937365559498140118026528983893712285756080457487950155378747131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25312274618914686827797490700590132644919468561428780402287439750776893735655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5062454923782937365559498140118026528983893712285756080457487950155378747131 + (14690709747263977165638906771178969223054459346831597787342778609613569825 : Int) * 5) * (25312274618914686827797490700590132644919468561428780402287439750776893735655 : Int) = (5135908472519257251387692673973921375099166009019914069394201843203446596256 : Int) * 5 * 5062454923782937365559498140118026528983893712285756080457487950155378747131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH3)) = N3.frac (5135908472519257251387692673973921375099166009019914069394201843203446596256) (25312274618914686827797490700590132644919468561428780402287439750776893735655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25312274618914686827797490700590132644919468561428780402287439750776893735655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25312274618914686827797490700590132644919468561428780402287439750776893735655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5135908472519257251387692673973921375099166009019914069394201843203446596256 : Int) * 25312274618914686827797490700590132644919468561428780402287439750776893735655 = (5135908472519257251387692673973921375099166009019914069394201843203446596256 : Int) * 25312274618914686827797490700590132644919468561428780402287439750776893735655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH3)) = q11EdgeS000G012082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 2 3 q11EdgeS000G012082F02LogH3 q11EdgeS000G012082F02LogH2 q11EdgeS000G012082F02LogH3_exact hBridge32
theorem q11EdgeS000G012082F02LogH1_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 1 5 = q11EdgeS000G012082F02LogH1 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH1 = N3.frac (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073) (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F02LogH2 = N3.frac (5135908472519257251387692673973921375099166009019914069394201843203446596256) (25312274618914686827797490700590132644919468561428780402287439750776893735655) := rfl
  have hInt19 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25312274618914686827797490700590132644919468561428780402287439750776893735655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74223841125281251459225 : Int) * (5135908472519257251387692673973921375099166009019914069394201843203446596256 : Int) * (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) = (76241370899651052096469273745446542751872607307967295573396966590043201678616503566349271884332320 : Int) * 3711721007315450978369689 * 25312274618914686827797490700590132644919468561428780402287439750776893735655 := rfl
  have hBridge23 : ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH2) = N3.frac (76241370899651052096469273745446542751872607307967295573396966590043201678616503566349271884332320) (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 + (76241370899651052096469273745446542751872607307967295573396966590043201678616503566349271884332320 : Int) * 3) * (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) = (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073 : Int) * 3 * 18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH2)) = N3.frac (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073) (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073 : Int) * 18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 = (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073 : Int) * 18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH2)) = q11EdgeS000G012082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 1 4 q11EdgeS000G012082F02LogH2 q11EdgeS000G012082F02LogH1 q11EdgeS000G012082F02LogH2_exact hBridge32
theorem q11EdgeS000G012082F02LogH0_exact : hsum (q11EdgeS000G012082F02LogY ^ 2) 0 6 = q11EdgeS000G012082F02LogH0 := by
  have hBridge1 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt2 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge6 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge8 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F02LogH0 = N3.frac (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876) (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F02LogH1 = N3.frac (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073) (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259) := rfl
  have hInt19 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74223841125281251459225 : Int) * (6339714800630540680953870775428908564164722763463388148231450049487395985243766977387976091139703073 : Int) * (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) = (470557984141595355364717087405834864319215713533897904489030750633078533228152233110261820903778076924628730207614466698425 : Int) * 3711721007315450978369689 * 18790420289192668886572204505050386064238550468466262557974159248692058350695451421464880457766112259 := rfl
  have hBridge23 : ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH1) = N3.frac (470557984141595355364717087405834864319215713533897904489030750633078533228152233110261820903778076924628730207614466698425) (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 + (470557984141595355364717087405834864319215713533897904489030750633078533228152233110261820903778076924628730207614466698425 : Int) * 1) * (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) = (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876 : Int) * 1 * 69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH1)) = N3.frac (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876) (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876 : Int) * 69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 = (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876 : Int) * 69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F02LogY ^ 2) * q11EdgeS000G012082F02LogH1)) = q11EdgeS000G012082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 0 5 q11EdgeS000G012082F02LogH1 q11EdgeS000G012082F02LogH0 q11EdgeS000G012082F02LogH1_exact hBridge32
theorem q11EdgeS000G012082F02LogP0_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F02LogP0 := by
  have hBridge1 : q11EdgeS000G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082F02LogP1_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F02LogP1 := by
  have hBridge1 : q11EdgeS000G012082F02LogP1 = N3.frac (74223841125281251459225) (3711721007315450978369689) := rfl
  have hBridge2 : q11EdgeS000G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt4 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge8 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge10 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74223841125281251459225 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1 * 3711721007315450978369689 := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogP0 * (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74223841125281251459225 : Int) * 3711721007315450978369689 = (74223841125281251459225 : Int) * 3711721007315450978369689 := rfl
  have hBridge19 : (q11EdgeS000G012082F02LogP0 * (q11EdgeS000G012082F02LogY ^ 2)) = q11EdgeS000G012082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 0 q11EdgeS000G012082F02LogP0 q11EdgeS000G012082F02LogP1 q11EdgeS000G012082F02LogP0_exact hBridge19
theorem q11EdgeS000G012082F02LogP2_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F02LogP2 := by
  have hBridge1 : q11EdgeS000G012082F02LogP2 = N3.frac (5509178591390992392876460733639566191837600625) (13776872836146826095286463866468039997348353956721) := rfl
  have hBridge2 : q11EdgeS000G012082F02LogP1 = N3.frac (74223841125281251459225) (3711721007315450978369689) := rfl
  have hBridge3 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt4 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge8 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge10 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge9.trans hBridge8
  have hInt11 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13776872836146826095286463866468039997348353956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74223841125281251459225 : Int) * (74223841125281251459225 : Int) * (13776872836146826095286463866468039997348353956721 : Int) = (5509178591390992392876460733639566191837600625 : Int) * 3711721007315450978369689 * 3711721007315450978369689 := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogP1 * (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (5509178591390992392876460733639566191837600625) (13776872836146826095286463866468039997348353956721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13776872836146826095286463866468039997348353956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13776872836146826095286463866468039997348353956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5509178591390992392876460733639566191837600625 : Int) * 13776872836146826095286463866468039997348353956721 = (5509178591390992392876460733639566191837600625 : Int) * 13776872836146826095286463866468039997348353956721 := rfl
  have hBridge19 : (q11EdgeS000G012082F02LogP1 * (q11EdgeS000G012082F02LogY ^ 2)) = q11EdgeS000G012082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 1 q11EdgeS000G012082F02LogP1 q11EdgeS000G012082F02LogP2 q11EdgeS000G012082F02LogP1_exact hBridge19
theorem q11EdgeS000G012082F02LogP3_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F02LogP3 := by
  have hBridge1 : q11EdgeS000G012082F02LogP3 = N3.frac (408912396498205776642905849878981483113364882627851004585004022015625) (51135908321039771369287860001192187161453471841270263438964524749044229769) := rfl
  have hBridge2 : q11EdgeS000G012082F02LogP2 = N3.frac (5509178591390992392876460733639566191837600625) (13776872836146826095286463866468039997348353956721) := rfl
  have hBridge3 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt4 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge8 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge10 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge9.trans hBridge8
  have hInt11 : (13776872836146826095286463866468039997348353956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51135908321039771369287860001192187161453471841270263438964524749044229769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5509178591390992392876460733639566191837600625 : Int) * (74223841125281251459225 : Int) * (51135908321039771369287860001192187161453471841270263438964524749044229769 : Int) = (408912396498205776642905849878981483113364882627851004585004022015625 : Int) * 13776872836146826095286463866468039997348353956721 * 3711721007315450978369689 := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogP2 * (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (408912396498205776642905849878981483113364882627851004585004022015625) (51135908321039771369287860001192187161453471841270263438964524749044229769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51135908321039771369287860001192187161453471841270263438964524749044229769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51135908321039771369287860001192187161453471841270263438964524749044229769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408912396498205776642905849878981483113364882627851004585004022015625 : Int) * 51135908321039771369287860001192187161453471841270263438964524749044229769 = (408912396498205776642905849878981483113364882627851004585004022015625 : Int) * 51135908321039771369287860001192187161453471841270263438964524749044229769 := rfl
  have hBridge19 : (q11EdgeS000G012082F02LogP2 * (q11EdgeS000G012082F02LogY ^ 2)) = q11EdgeS000G012082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 2 q11EdgeS000G012082F02LogP2 q11EdgeS000G012082F02LogP3 q11EdgeS000G012082F02LogP2_exact hBridge19
theorem q11EdgeS000G012082F02LogP4_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F02LogP4 := by
  have hBridge1 : q11EdgeS000G012082F02LogP4 = N3.frac (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625) (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841) := rfl
  have hBridge2 : q11EdgeS000G012082F02LogP3 = N3.frac (408912396498205776642905849878981483113364882627851004585004022015625) (51135908321039771369287860001192187161453471841270263438964524749044229769) := rfl
  have hBridge3 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt4 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge8 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge10 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge9.trans hBridge8
  have hInt11 : (51135908321039771369287860001192187161453471841270263438964524749044229769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408912396498205776642905849878981483113364882627851004585004022015625 : Int) * (74223841125281251459225 : Int) * (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 : Int) = (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625 : Int) * 51135908321039771369287860001192187161453471841270263438964524749044229769 * 3711721007315450978369689 := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogP3 * (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625) (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625 : Int) * 189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 = (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625 : Int) * 189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 := rfl
  have hBridge19 : (q11EdgeS000G012082F02LogP3 * (q11EdgeS000G012082F02LogY ^ 2)) = q11EdgeS000G012082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 3 q11EdgeS000G012082F02LogP3 q11EdgeS000G012082F02LogP4 q11EdgeS000G012082F02LogP3_exact hBridge19
theorem q11EdgeS000G012082F02LogP5_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F02LogP5 := by
  have hBridge1 : q11EdgeS000G012082F02LogP5 = N3.frac (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625) (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449) := rfl
  have hBridge2 : q11EdgeS000G012082F02LogP4 = N3.frac (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625) (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841) := rfl
  have hBridge3 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt4 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge8 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge10 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge9.trans hBridge8
  have hInt11 : (189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30351048751840839121310591814525763771446017744106274033827939035239166814322513557000390625 : Int) * (74223841125281251459225 : Int) * (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 : Int) = (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625 : Int) * 189802225143360291783557621263135212770086368368346086444183426754465235865610620418837176341071841 * 3711721007315450978369689 := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogP4 * (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625) (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625 : Int) * 704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 = (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625 : Int) * 704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 := rfl
  have hBridge19 : (q11EdgeS000G012082F02LogP4 * (q11EdgeS000G012082F02LogY ^ 2)) = q11EdgeS000G012082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 4 q11EdgeS000G012082F02LogP4 q11EdgeS000G012082F02LogP5 q11EdgeS000G012082F02LogP4_exact hBridge19
theorem q11EdgeS000G012082F02LogP6_exact : (q11EdgeS000G012082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F02LogP6 := by
  have hBridge1 : q11EdgeS000G012082F02LogP6 = N3.frac (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625) (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361) := rfl
  have hBridge2 : q11EdgeS000G012082F02LogP5 = N3.frac (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625) (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449) := rfl
  have hBridge3 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hInt4 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge8 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge10 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge9.trans hBridge8
  have hInt11 : (704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2252771420542300270977306319528902828133373744164551820881402954753269528869881975128857026880615658202176259765625 : Int) * (74223841125281251459225 : Int) * (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 : Int) = (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625 : Int) * 704492906299827279200897309097841182776125466338839510621137054692810147746147920065140131297950430687432957696065005827449 * 3711721007315450978369689 := rfl
  have hBridge15 : (q11EdgeS000G012082F02LogP5 * (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625) (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625 : Int) * 2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 = (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625 : Int) * 2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 := rfl
  have hBridge19 : (q11EdgeS000G012082F02LogP5 * (q11EdgeS000G012082F02LogY ^ 2)) = q11EdgeS000G012082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02LogY ^ 2) 5 q11EdgeS000G012082F02LogP5 q11EdgeS000G012082F02LogP6 q11EdgeS000G012082F02LogP5_exact hBridge19
def q11EdgeS000G012082F02LogPositive : QI := ⟨((218597011613 : Rat) / 68719476736), ((3497552185851 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082F02LogPositive_exact : logPos q11EdgeS000G012082F02LogArgument q11EdgeS000G012082F02LogK = q11EdgeS000G012082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082F02LogArgument q11EdgeS000G012082F02LogK q11EdgeS000G012082F02LogDown q11EdgeS000G012082F02LogUp q11EdgeS000G012082F02LogY q11EdgeS000G012082F02LogH0 q11EdgeS000G012082F02LogP6 q11EdgeS000G012082F02LogPositive
    q11EdgeS000G012082F02LogDown_exact q11EdgeS000G012082F02LogUp_exact q11EdgeS000G012082F02LogY_exact q11EdgeS000G012082F02LogH0_exact q11EdgeS000G012082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02LogDown = N3.frac (827071100091) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082F02LogUp = N3.frac (206767775023) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G012082F02LogY = N3.frac (-272440527685) (1926582727867) := rfl
  have hBridge7 : q11EdgeS000G012082F02LogH0 = N3.frac (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876) (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451) := rfl
  have hBridge8 : q11EdgeS000G012082F02LogP6 = N3.frac (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625) (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827071100091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827071100090 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926582727867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926582727866 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272440527685 : Int) * 1 < (0 : Int) * 1926582727867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272440527684 rfl
  have hBridge16 : q11EdgeS000G012082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082F02LogY) = N3.frac (272440527685) (1926582727867) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272440527685) (1926582727867))
  have hInt18 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272440527685 : Int) * (70215355707824495996253550688092111959155636881079009455981599165221283160096796319559134819400870714980491542118050043615876 : Int) * (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) = (-19129508560629682372588487132518709828038460878923412928364731656223041883929575524978656576759630393137748350215320956445946522883527060 : Int) * 1926582727867 * 69744797723682900640888833600686277094836421167545111551492568414588204626868644086448872998497092638055862811910435576917451 := rfl
  have hBridge22 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0) = N3.frac (-19129508560629682372588487132518709828038460878923412928364731656223041883929575524978656576759630393137748350215320956445946522883527060) (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19129508560629682372588487132518709828038460878923412928364731656223041883929575524978656576759630393137748350215320956445946522883527060 : Int) * (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) = (-38259017121259364745176974265037419656076921757846825856729463312446083767859151049957313153519260786275496700430641912891893045767054120 : Int) * 1 * 134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) = N3.frac (-38259017121259364745176974265037419656076921757846825856729463312446083767859151049957313153519260786275496700430641912891893045767054120) (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5037784800866462992301302206488542057879899076988356038568182066508970081495171876088233346330593301063318996497779580172057546999629688434905371518935718290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272440527685 : Int) * (167209348009905851904391930833222248680162031132091830958399292408853266491831304224299867936685187152802202037826225649457859687744140625 : Int) * (5037784800866462992301302206488542057879899076988356038568182066508970081495171876088233346330593301063318996497779580172057546999629688434905371518935718290987 : Int) = (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * 1926582727867 * 2614881119817784529228410869920308298112854295576019334000690074665229668469054925522314581564680746173190822739906738952382606058688062234465793361 := rfl
  have hBridge32 : ((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) = N3.frac (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125) (5037784800866462992301302206488542057879899076988356038568182066508970081495171876088233346330593301063318996497779580172057546999629688434905371518935718290987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926582727867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272440527685 : Int) * (-272440527685 : Int) * (3711721007315450978369689 : Int) = (74223841125281251459225 : Int) * 1926582727867 * 1926582727867 := rfl
  have hBridge37 : (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) = N3.frac (74223841125281251459225) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082F02LogY ^ 2) = (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogY) := pow_two q11EdgeS000G012082F02LogY
  have hBridge39 : (q11EdgeS000G012082F02LogY ^ 2) = N3.frac (74223841125281251459225) (3711721007315450978369689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711721007315450978369689 - (74223841125281251459225 : Int) * 1) * (3711721007315450978369689 : Int) = (3637497166190169726910464 : Int) * 1 * 3711721007315450978369689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2)) = N3.frac (3637497166190169726910464) (3711721007315450978369689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5037784800866462992301302206488542057879899076988356038568182066508970081495171876088233346330593301063318996497779580172057546999629688434905371518935718290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711721007315450978369689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4937043463372103723414339090325846853233447458253926882363873370237353782743185404136166790389003652270982604081871818055909163810796268727695964464485406605312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637497166190169726910464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * 3711721007315450978369689 * (4937043463372103723414339090325846853233447458253926882363873370237353782743185404136166790389003652270982604081871818055909163810796268727695964464485406605312 : Int) = (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * 5037784800866462992301302206488542057879899076988356038568182066508970081495171876088233346330593301063318996497779580172057546999629688434905371518935718290987 * (3637497166190169726910464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))) = N3.frac (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125) (4937043463372103723414339090325846853233447458253926882363873370237353782743185404136166790389003652270982604081871818055909163810796268727695964464485406605312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4937043463372103723414339090325846853233447458253926882363873370237353782743185404136166790389003652270982604081871818055909163810796268727695964464485406605312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * (2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 : Int) = (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * 1 * 4937043463372103723414339090325846853233447458253926882363873370237353782743185404136166790389003652270982604081871818055909163810796268727695964464485406605312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2)))) = N3.frac (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125) (2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G012082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G012082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206767775023 : Int) * 1099511627776 - (827071100091 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G012082F02LogUp - q11EdgeS000G012082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827071100091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827071100091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827071100091 : Int) = (1 : Int) * 1099511627776 * (827071100091 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082F02LogUp - q11EdgeS000G012082F02LogDown) / q11EdgeS000G012082F02LogDown) = N3.frac (1) (827071100091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38259017121259364745176974265037419656076921757846825856729463312446083767859151049957313153519260786275496700430641912891893045767054120 : Int) * 2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 - (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * 134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017) * (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 : Int) = (-7731503687156774213582197770030199673623212433038904191377354156795126013378258033165107419151567098053884007106908058826625223975217480423755320315495096196135 : Int) * 134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 * 2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) = N3.frac (-7731503687156774213582197770030199673623212433038904191377354156795126013378258033165107419151567098053884007106908058826625223975217480423755320315495096196135) (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7731503687156774213582197770030199673623212433038904191377354156795126013378258033165107419151567098053884007106908058826625223975217480423755320315495096196135 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216) * (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 : Int) = (8237474882950397680610306335923758797212944934670932448781622545246150477649918311470331348091248785654233745099807937872712842926495454972498794821689058254403814989084557961 : Int) * 27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogK : Rat) * L2.lo)) = N3.frac (8237474882950397680610306335923758797212944934670932448781622545246150477649918311470331348091248785654233745099807937872712842926495454972498794821689058254403814989084557961) (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3017082116505174497642096110754684188087106780044066428111255948478382867231946635860990816348835565276711591383366111034166711217708830889147533839407748481024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38259017121259364745176974265037419656076921757846825856729463312446083767859151049957313153519260786275496700430641912891893045767054120 : Int) * 2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 + (45554603005683554900001999805259091159305638552928496364184122506798598688770449264870025620346324557632414649615359246270181127499702999141845703125 : Int) * 134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017) * (3017082116505174497642096110754684188087106780044066428111255948478382867231946635860990816348835565276711591383366111034166711217708830889147533839407748481024 : Int) = (-859055965128285883050795506914461741989723603059353349245880804087008368692076540223573059480491837156251651870999437392787480061919277290973539370486054525265 : Int) * 134369122653025134826426731597910015528642592153112762060655365091555466667514583206358207910472368525894267471702728111461788646656307017 * 2468521731686051861707169545162923426616723729126963441181936685118676891371592702068083395194501826135491302040935909027954581905398134363847982232242703302656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) = N3.frac (-859055965128285883050795506914461741989723603059353349245880804087008368692076540223573059480491837156251651870999437392787480061919277290973539370486054525265) (3017082116505174497642096110754684188087106780044066428111255948478382867231946635860990816348835565276711591383366111034166711217708830889147533839407748481024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3017082116505174497642096110754684188087106780044066428111255948478382867231946635860990816348835565276711591383366111034166711217708830889147533839407748481024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827071100091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-859055965128285883050795506914461741989723603059353349245880804087008368692076540223573059480491837156251651870999437392787480061919277290973539370486054525265 : Int) * 827071100091 + (1 : Int) * 3017082116505174497642096110754684188087106780044066428111255948478382867231946635860990816348835565276711591383366111034166711217708830889147533839407748481024) * (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 : Int) = (-7731503686121741744619146081864900939489552984268964309068484326196721861224874702361626364310772955185691152706778013060891988423003872152604176061512606082009 : Int) * 3017082116505174497642096110754684188087106780044066428111255948478382867231946635860990816348835565276711591383366111034166711217708830889147533839407748481024 * 827071100091 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogUp - q11EdgeS000G012082F02LogDown) / q11EdgeS000G012082F02LogDown)) = N3.frac (-7731503686121741744619146081864900939489552984268964309068484326196721861224874702361626364310772955185691152706778013060891988423003872152604176061512606082009) (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7731503686121741744619146081864900939489552984268964309068484326196721861224874702361626364310772955185691152706778013060891988423003872152604176061512606082009 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216) * (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 : Int) = (8237474883049106068852915396536249602507702183907411318293492894720140645402984359947981826822998486341826961150511715777527110768260389823924790291619648645957468612929977719 : Int) * 27153739048546570478778864996792157692783961020396597853001303536305445805087519722748917347139520087490404322450294999307500400959379478002327804554669736329216 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogUp - q11EdgeS000G012082F02LogDown) / q11EdgeS000G012082F02LogDown)) + ((q11EdgeS000G012082F02LogK : Rat) * L2.hi)) = N3.frac (8237474883049106068852915396536249602507702183907411318293492894720140645402984359947981826822998486341826961150511715777527110768260389823924790291619648645957468612929977719) (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497552185808 : Int) * 2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 ≤ (8237474882950397680610306335923758797212944934670932448781622545246150477649918311470331348091248785654233745099807937872712842926495454972498794821689058254403814989084557961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1786416595682501191475154436145947867228466425072897358954600168931870304245741078539897601711070523066592720111779532767440501905803373892137747781448846272709995804529524736 rfl
  have hInt115 : (8237474882950397680610306335923758797212944934670932448781622545246150477649918311470331348091248785654233745099807937872712842926495454972498794821689058254403814989084557961 : Int) * 1099511627776 < ((3497552185808 : Int)+1) * 2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803165756817133596921572648661653841449203197386189808117820288555755371440858626464691226102985881761517433320140995578382824296530026643667745054041355327290004195470475263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogK : Rat) * L2.lo))) = N3.frac (3497552185808) 1099511627776 := root129_rdn_cert (3497552185808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497552185851 : Int)-1) * 2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 < (8237474883049106068852915396536249602507702183907411318293492894720140645402984359947981826822998486341826961150511715777527110768260389823924790291619648645957468612929977719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1554978422474308314058629761698298689543357257416102846329855674444547301910158094678948289137104947930127270486235763891474716657789545332892551844723276667068682525101522943 rfl
  have hInt119 : (8237474883049106068852915396536249602507702183907411318293492894720140645402984359947981826822998486341826961150511715777527110768260389823924790291619648645957468612929977719 : Int) * 1099511627776 ≤ (3497552185851 : Int) * 2589582352499634788396727084807601708677669622459087167072420457487625675686599705004588827814056404828110153431920528345823326202333400535805492835490201600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034603930025326474338097323109303019134312365042984320742564783043078373776441610325640538676951456897982882945684764454348609544543855202912940990766924932931317474898477056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogUp - q11EdgeS000G012082F02LogDown) / q11EdgeS000G012082F02LogDown)) + ((q11EdgeS000G012082F02LogK : Rat) * L2.hi))) = N3.frac (3497552185851) 1099511627776 := root129_rup_cert (3497552185851 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082F02LogPositive.lo = N3.frac (218597011613) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G012082F02LogPositive.hi = N3.frac (3497552185851) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497552185808 : Int) * 68719476736 = (218597011613 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogK : Rat) * L2.lo))) = q11EdgeS000G012082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497552185851 : Int) * 1099511627776 = (3497552185851 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082F02LogY * q11EdgeS000G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F02LogY) * q11EdgeS000G012082F02LogP6) / ((1 : Rat) - (q11EdgeS000G012082F02LogY ^ 2))))) + ((q11EdgeS000G012082F02LogUp - q11EdgeS000G012082F02LogDown) / q11EdgeS000G012082F02LogDown)) + ((q11EdgeS000G012082F02LogK : Rat) * L2.hi))) = q11EdgeS000G012082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082F02LogValue : QI := ⟨((218597011613 : Rat) / 68719476736), ((3497552185851 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082F02LogValue_exact : logI q11EdgeS000G012082F02LogArgument = q11EdgeS000G012082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082F02LogArgument q11EdgeS000G012082F02LogK q11EdgeS000G012082F02LogPositive q11EdgeS000G012082F02LogValue q11EdgeS000G012082F02LogK_exact q11EdgeS000G012082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02LogArgument = N3.frac (37617754133337319006174430030983137974118761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (37617754133337319006174430030983137974118761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37617754133337319006174430030983137974118760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F02LogPositive.lo = N3.frac (218597011613) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G012082F02LogPositive.hi = N3.frac (3497552185851) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082F02LogValue.lo = N3.frac (218597011613) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G012082F02LogValue.hi = N3.frac (3497552185851) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218597011613 : Int) * 68719476736 = (218597011613 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G012082F02LogPositive.lo = q11EdgeS000G012082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497552185851 : Int) * 1099511627776 = (3497552185851 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082F02LogPositive.hi = q11EdgeS000G012082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082F02AtanMagnitude : Rat := ((6133270002279022003181 : Rat) / 27444716825000000000)
def q11EdgeS000G012082F02AtanReduced : Rat := ((27444716825000000000 : Rat) / 6133270002279022003181)
def q11EdgeS000G012082F02AtanRatio : Rat := ((27444716825000000000 : Rat) / 6133270002279022003181)
def q11EdgeS000G012082F02AtanDown : Rat := ((307500987 : Rat) / 68719476736)
def q11EdgeS000G012082F02AtanUp : Rat := ((4920015793 : Rat) / 1099511627776)
def q11EdgeS000G012082F02AtanIndex : Nat := 0
theorem q11EdgeS000G012082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082F02AtanArgument = q11EdgeS000G012082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082F02AtanArgument = N3.frac (6133270002279022003181) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (6133270002279022003181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133270002279022003181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082F02AtanMagnitude = N3.frac (6133270002279022003181) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133270002279022003181 : Int) * 27444716825000000000 = (6133270002279022003181 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082F02AtanArgument = q11EdgeS000G012082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082F02AtanMagnitude = q11EdgeS000G012082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G012082F02AtanMagnitude = N3.frac (6133270002279022003181) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (6133270002279022003181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6105825285454022003180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (6133270002279022003181 : Int) = (27444716825000000000 : Int) * 1 * (6133270002279022003181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082F02AtanMagnitude) = N3.frac (27444716825000000000) (6133270002279022003181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082F02AtanReduced = N3.frac (27444716825000000000) (6133270002279022003181) := rfl
  have hInt14 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 6133270002279022003181 = (27444716825000000000 : Int) * 6133270002279022003181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082F02AtanMagnitude) = q11EdgeS000G012082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082F02AtanIndex_exact : atIdx q11EdgeS000G012082F02AtanReduced = q11EdgeS000G012082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G012082F02AtanReduced = N3.frac (27444716825000000000) (6133270002279022003181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133270002279022003181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133270002279022003180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 6133270002279022003181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5913712267679022003180 rfl
  have hBridge13 : q11EdgeS000G012082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082F02AtanIndex]
theorem q11EdgeS000G012082F02AtanRatio_exact : (q11EdgeS000G012082F02AtanReduced - (q11EdgeS000G012082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082F02AtanReduced * ((q11EdgeS000G012082F02AtanIndex : Rat) / 4)) = q11EdgeS000G012082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G012082F02AtanReduced = N3.frac (27444716825000000000) (6133270002279022003181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 6133270002279022003181) * (6133270002279022003181 : Int) = (27444716825000000000 : Int) * 6133270002279022003181 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082F02AtanReduced - ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (6133270002279022003181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133270002279022003181 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082F02AtanReduced * ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082F02AtanReduced * ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (6133270002279022003181 : Int) = (27444716825000000000 : Int) * 6133270002279022003181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F02AtanReduced - ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F02AtanReduced * ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (6133270002279022003181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082F02AtanRatio = N3.frac (27444716825000000000) (6133270002279022003181) := rfl
  have hInt35 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133270002279022003181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 6133270002279022003181 = (27444716825000000000 : Int) * 6133270002279022003181 := rfl
  have hBridge38 : ((q11EdgeS000G012082F02AtanReduced - ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F02AtanReduced * ((q11EdgeS000G012082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082F02AtanDown_exact : rdn q11EdgeS000G012082F02AtanRatio = q11EdgeS000G012082F02AtanDown := by
  have hBridge1 : q11EdgeS000G012082F02AtanRatio = N3.frac (27444716825000000000) (6133270002279022003181) := rfl
  have hInt2 : 0 < (6133270002279022003181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4920015792 : Int) * 6133270002279022003181 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2294460285234005765648 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((4920015792 : Int)+1) * 6133270002279022003181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3838809717045016237532 rfl
  have hBridge5 : (rdn q11EdgeS000G012082F02AtanRatio) = N3.frac (4920015792) 1099511627776 := root129_rdn_cert (4920015792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4920015792 : Int) * 68719476736 = (307500987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082F02AtanRatio) = q11EdgeS000G012082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082F02AtanUp_exact : rup q11EdgeS000G012082F02AtanRatio = q11EdgeS000G012082F02AtanUp := by
  have hBridge1 : q11EdgeS000G012082F02AtanRatio = N3.frac (27444716825000000000) (6133270002279022003181) := rfl
  have hInt2 : 0 < (6133270002279022003181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4920015793 : Int)-1) * 6133270002279022003181 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294460285234005765647 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (4920015793 : Int) * 6133270002279022003181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3838809717045016237533 rfl
  have hBridge5 : (rup q11EdgeS000G012082F02AtanRatio) = N3.frac (4920015793) 1099511627776 := root129_rup_cert (4920015793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F02AtanUp = N3.frac (4920015793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4920015793 : Int) * 1099511627776 = (4920015793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082F02AtanRatio) = q11EdgeS000G012082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082F02AtanH0 : Rat := ((904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G012082F02AtanH1 : Rat := ((191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G012082F02AtanH2 : Rat := ((8108930482424448466091284759004185387648037370535275696846123723077 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G012082F02AtanH3 : Rat := ((245304376915959039084165938288470912665975831 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G012082F02AtanH4 : Rat := ((51945180299853043583135 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G012082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F02AtanP1 : Rat := ((94556857005974169 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G012082F02AtanP2 : Rat := ((8940999206848246287689356695240561 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G012082F02AtanP3 : Rat := ((845432783492478085216400742130133143475425607068809 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G012082F02AtanP4 : Rat := ((79941466816860969206165493338172054643777137533367001696869659594721 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G012082F02AtanP5 : Rat := ((7559013846649751686980613551453416111518434739131075725930239357097097669288334761849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G012082F02AtanP6 : Rat := ((714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G012082F02AtanH6_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 6 0 = q11EdgeS000G012082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082F02AtanH5_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 5 1 = q11EdgeS000G012082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-94556857005974169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH6)) = q11EdgeS000G012082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F02AtanDown ^ 2) 5 0 q11EdgeS000G012082F02AtanH6 q11EdgeS000G012082F02AtanH5 q11EdgeS000G012082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07b979334776792e : q11EdgeS000G012082F02AtanH4 = N3.frac (51945180299853043583135) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanH4_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 4 2 = q11EdgeS000G012082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH4 = N3.frac (51945180299853043583135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_07b979334776792e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-94556857005974169 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-94556857005974169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH5) = N3.frac (-94556857005974169) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-94556857005974169 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51945180299853043583135 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH5)) = N3.frac (51945180299853043583135) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51945180299853043583135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51945180299853043583135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH5)) = q11EdgeS000G012082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F02AtanDown ^ 2) 4 1 q11EdgeS000G012082F02AtanH5 q11EdgeS000G012082F02AtanH4 q11EdgeS000G012082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb7e9676861d7111 : q11EdgeS000G012082F02AtanH3 = N3.frac (245304376915959039084165938288470912665975831) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanH3_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 3 3 = q11EdgeS000G012082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH3 = N3.frac (245304376915959039084165938288470912665975831) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_eb7e9676861d7111
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F02AtanH4 = N3.frac (51945180299853043583135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_07b979334776792e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-94556857005974169 : Int) * (51945180299853043583135 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-545752553973638960994672951580557115535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH4) = N3.frac (-545752553973638960994672951580557115535) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-545752553973638960994672951580557115535 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245304376915959039084165938288470912665975831 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH4)) = N3.frac (245304376915959039084165938288470912665975831) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245304376915959039084165938288470912665975831 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245304376915959039084165938288470912665975831 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH4)) = q11EdgeS000G012082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F02AtanDown ^ 2) 3 2 q11EdgeS000G012082F02AtanH4 q11EdgeS000G012082F02AtanH3 q11EdgeS000G012082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61d812fba52e35be : q11EdgeS000G012082F02AtanH2 = N3.frac (8108930482424448466091284759004185387648037370535275696846123723077) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanH2_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 2 4 = q11EdgeS000G012082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH2 = N3.frac (8108930482424448466091284759004185387648037370535275696846123723077) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_61d812fba52e35be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F02AtanH3 = N3.frac (245304376915959039084165938288470912665975831) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_eb7e9676861d7111
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-94556857005974169 : Int) * (245304376915959039084165938288470912665975831 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-23195210890981929680674527687580181376995061401173947164309439 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH3) = N3.frac (-23195210890981929680674527687580181376995061401173947164309439) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-23195210890981929680674527687580181376995061401173947164309439 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108930482424448466091284759004185387648037370535275696846123723077 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH3)) = N3.frac (8108930482424448466091284759004185387648037370535275696846123723077) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108930482424448466091284759004185387648037370535275696846123723077 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108930482424448466091284759004185387648037370535275696846123723077 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH3)) = q11EdgeS000G012082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F02AtanDown ^ 2) 2 3 q11EdgeS000G012082F02AtanH3 q11EdgeS000G012082F02AtanH2 q11EdgeS000G012082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f1438c8a4882ae64 : q11EdgeS000G012082F02AtanH1 = N3.frac (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanH1_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 1 5 = q11EdgeS000G012082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH1 = N3.frac (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f1438c8a4882ae64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F02AtanH2 = N3.frac (8108930482424448466091284759004185387648037370535275696846123723077) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_61d812fba52e35be
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-94556857005974169 : Int) * (8108930482424448466091284759004185387648037370535275696846123723077 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-766754980097993708023318146771658324678740311189499965292147629361850999105571198013 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH2) = N3.frac (-766754980097993708023318146771658324678740311189499965292147629361850999105571198013) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-766754980097993708023318146771658324678740311189499965292147629361850999105571198013 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH2)) = N3.frac (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH2)) = q11EdgeS000G012082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F02AtanDown ^ 2) 1 4 q11EdgeS000G012082F02AtanH2 q11EdgeS000G012082F02AtanH1 q11EdgeS000G012082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_860d2505aa5d0e78 : q11EdgeS000G012082F02AtanH0 = N3.frac (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanH0_exact : hsum (-q11EdgeS000G012082F02AtanDown ^ 2) 0 6 = q11EdgeS000G012082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge8 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (-94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F02AtanH0 = N3.frac (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_860d2505aa5d0e78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F02AtanH1 = N3.frac (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f1438c8a4882ae64
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-94556857005974169 : Int) * (191467145752827563248698095582085708463701581836045302714682754660978320796828032866632521 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-6034843840764043443480208450277840516643817853063872249923277987639294705805338850379312230676438047116683 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH1) = N3.frac (-6034843840764043443480208450277840516643817853063872249923277987639294705805338850379312230676438047116683) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-6034843840764043443480208450277840516643817853063872249923277987639294705805338850379312230676438047116683 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH1)) = N3.frac (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F02AtanDown ^ 2)) * q11EdgeS000G012082F02AtanH1)) = q11EdgeS000G012082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F02AtanDown ^ 2) 0 5 q11EdgeS000G012082F02AtanH1 q11EdgeS000G012082F02AtanH0 q11EdgeS000G012082F02AtanH1_exact hBridge33
theorem q11EdgeS000G012082F02AtanP0_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_030dd7d47e82b95b : q11EdgeS000G012082F02AtanP1 = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanP1_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP1 = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_030dd7d47e82b95b
  have hBridge2 : q11EdgeS000G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge10 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (94556857005974169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02AtanP0 * (q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94556857005974169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (94556857005974169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F02AtanP0 * (q11EdgeS000G012082F02AtanDown ^ 2)) = q11EdgeS000G012082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02AtanDown ^ 2) 0 q11EdgeS000G012082F02AtanP0 q11EdgeS000G012082F02AtanP1 q11EdgeS000G012082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4aff6ec7e9d6b489 : q11EdgeS000G012082F02AtanP2 = N3.frac (8940999206848246287689356695240561) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanP2_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP2 = N3.frac (8940999206848246287689356695240561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4aff6ec7e9d6b489
  have hBridge2 : q11EdgeS000G012082F02AtanP1 = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_030dd7d47e82b95b
  have hBridge3 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge10 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94556857005974169 : Int) * (94556857005974169 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (8940999206848246287689356695240561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02AtanP1 * (q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (8940999206848246287689356695240561) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8940999206848246287689356695240561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (8940999206848246287689356695240561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F02AtanP1 * (q11EdgeS000G012082F02AtanDown ^ 2)) = q11EdgeS000G012082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02AtanDown ^ 2) 1 q11EdgeS000G012082F02AtanP1 q11EdgeS000G012082F02AtanP2 q11EdgeS000G012082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9561f5258d355491 : q11EdgeS000G012082F02AtanP3 = N3.frac (845432783492478085216400742130133143475425607068809) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanP3_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP3 = N3.frac (845432783492478085216400742130133143475425607068809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9561f5258d355491
  have hBridge2 : q11EdgeS000G012082F02AtanP2 = N3.frac (8940999206848246287689356695240561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4aff6ec7e9d6b489
  have hBridge3 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge10 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8940999206848246287689356695240561 : Int) * (94556857005974169 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (845432783492478085216400742130133143475425607068809 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02AtanP2 * (q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (845432783492478085216400742130133143475425607068809) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (845432783492478085216400742130133143475425607068809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (845432783492478085216400742130133143475425607068809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F02AtanP2 * (q11EdgeS000G012082F02AtanDown ^ 2)) = q11EdgeS000G012082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02AtanDown ^ 2) 2 q11EdgeS000G012082F02AtanP2 q11EdgeS000G012082F02AtanP3 q11EdgeS000G012082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cae1a49a40d8fdc8 : q11EdgeS000G012082F02AtanP4 = N3.frac (79941466816860969206165493338172054643777137533367001696869659594721) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanP4_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP4 = N3.frac (79941466816860969206165493338172054643777137533367001696869659594721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cae1a49a40d8fdc8
  have hBridge2 : q11EdgeS000G012082F02AtanP3 = N3.frac (845432783492478085216400742130133143475425607068809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9561f5258d355491
  have hBridge3 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge10 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (845432783492478085216400742130133143475425607068809 : Int) * (94556857005974169 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (79941466816860969206165493338172054643777137533367001696869659594721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02AtanP3 * (q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (79941466816860969206165493338172054643777137533367001696869659594721) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79941466816860969206165493338172054643777137533367001696869659594721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (79941466816860969206165493338172054643777137533367001696869659594721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F02AtanP3 * (q11EdgeS000G012082F02AtanDown ^ 2)) = q11EdgeS000G012082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02AtanDown ^ 2) 3 q11EdgeS000G012082F02AtanP3 q11EdgeS000G012082F02AtanP4 q11EdgeS000G012082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d74048fdda3e368a : q11EdgeS000G012082F02AtanP5 = N3.frac (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanP5_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP5 = N3.frac (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d74048fdda3e368a
  have hBridge2 : q11EdgeS000G012082F02AtanP4 = N3.frac (79941466816860969206165493338172054643777137533367001696869659594721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cae1a49a40d8fdc8
  have hBridge3 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge10 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79941466816860969206165493338172054643777137533367001696869659594721 : Int) * (94556857005974169 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02AtanP4 * (q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F02AtanP4 * (q11EdgeS000G012082F02AtanDown ^ 2)) = q11EdgeS000G012082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02AtanDown ^ 2) 4 q11EdgeS000G012082F02AtanP4 q11EdgeS000G012082F02AtanP5 q11EdgeS000G012082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b4fe242f9eaad05 : q11EdgeS000G012082F02AtanP6 = N3.frac (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanP6_exact : (q11EdgeS000G012082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G012082F02AtanP6 = N3.frac (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_3b4fe242f9eaad05
  have hBridge2 : q11EdgeS000G012082F02AtanP5 = N3.frac (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d74048fdda3e368a
  have hBridge3 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (307500987 : Int) * (307500987 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (94556857005974169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F02AtanDown ^ 2) = (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanDown) := pow_two q11EdgeS000G012082F02AtanDown
  have hBridge10 : (q11EdgeS000G012082F02AtanDown ^ 2) = N3.frac (94556857005974169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7559013846649751686980613551453416111518434739131075725930239357097097669288334761849 : Int) * (94556857005974169 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F02AtanP5 * (q11EdgeS000G012082F02AtanDown ^ 2)) = N3.frac (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F02AtanP5 * (q11EdgeS000G012082F02AtanDown ^ 2)) = q11EdgeS000G012082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F02AtanDown ^ 2) 5 q11EdgeS000G012082F02AtanP5 q11EdgeS000G012082F02AtanP6 q11EdgeS000G012082F02AtanP5_exact hBridge19
def q11EdgeS000G012082F02AtanSeries : QI := ⟨((17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Rat) / (5005 * 2 ^ 468)), ((17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G012082F02AtanShifted : QI := ⟨((17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Rat) / (5005 * 2 ^ 468)), ((17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G012082F02AtanPositive : QI := ⟨((113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113 : Rat) / (95462799072265625 * 2 ^ 468)), ((113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G012082F02AtanValue : QI := ⟨((1722188843223 : Rat) / 1099511627776), ((1722188843225 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bd00acb68c6fd5ef : q11EdgeS000G012082F02AtanSeries.lo = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea798aa909867284 : q11EdgeS000G012082F02AtanSeries.hi = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanSeries_exact : atser q11EdgeS000G012082F02AtanRatio = q11EdgeS000G012082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082F02AtanRatio q11EdgeS000G012082F02AtanDown q11EdgeS000G012082F02AtanUp q11EdgeS000G012082F02AtanH0 q11EdgeS000G012082F02AtanP6 q11EdgeS000G012082F02AtanSeries
    q11EdgeS000G012082F02AtanDown_exact q11EdgeS000G012082F02AtanUp_exact q11EdgeS000G012082F02AtanH0_exact q11EdgeS000G012082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02AtanDown = N3.frac (307500987) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G012082F02AtanUp = N3.frac (4920015793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082F02AtanH0 = N3.frac (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_860d2505aa5d0e78
  have hBridge7 : q11EdgeS000G012082F02AtanP6 = N3.frac (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_3b4fe242f9eaad05
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (307500987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307500987 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (307500987 : Int) * (904182859524085028694006549555444477699121137511850086350057100761912835374418445394673735065905274229247849077 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (278037121732138496595330334972763588116179238817456625748677785990646648885602186509867778075742381873999377858804538999 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanH0) = N3.frac (278037121732138496595330334972763588116179238817456625748677785990646648885602186509867778075742381873999377858804538999) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (307500987 : Int) * (714756591403839325544560337743100094498417589969383407419996794403307131559679772730119570188860678481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) = N3.frac (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) / (13 : Rat)) = N3.frac (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((278037121732138496595330334972763588116179238817456625748677785990646648885602186509867778075742381873999377858804538999 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanH0) - ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) / (13 : Rat))) = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((278037121732138496595330334972763588116179238817456625748677785990646648885602186509867778075742381873999377858804538999 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (219788357321436308194366616337056631498056678853746697563072137815853019018740379518447452461090435038397160747 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (17068911400598177518421730721851648314867734937551398927120424437316797383432260692398736138421451630500250102537688492210417042251224478981547 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanH0) + ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) / (13 : Rat))) = N3.frac (17068911400598177518421730721851648314867734937551398927120424437316797383432260692398736138421451630500250102537688492210417042251224478981547) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4920015793 : Int) * 68719476736 - (307500987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G012082F02AtanUp - q11EdgeS000G012082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((17068911400598177518421730721851648314867734937551398927120424437316797383432260692398736138421451630500250102537688492210417042251224478981547 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanH0) + ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F02AtanUp - q11EdgeS000G012082F02AtanDown)) = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082F02AtanSeries.lo = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd00acb68c6fd5ef
  have hBridge52 : q11EdgeS000G012082F02AtanSeries.hi = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea798aa909867284
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanH0) - ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) / (13 : Rat))) = q11EdgeS000G012082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanH0) + ((q11EdgeS000G012082F02AtanDown * q11EdgeS000G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F02AtanUp - q11EdgeS000G012082F02AtanDown)) = q11EdgeS000G012082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ac3d6dd744c0eaf : q11EdgeS000G012082F02AtanShifted.lo = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27b0b12ff9533286 : q11EdgeS000G012082F02AtanShifted.hi = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanShifted_exact : atanS q11EdgeS000G012082F02AtanReduced = q11EdgeS000G012082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082F02AtanReduced q11EdgeS000G012082F02AtanRatio q11EdgeS000G012082F02AtanIndex q11EdgeS000G012082F02AtanSeries q11EdgeS000G012082F02AtanShifted
    q11EdgeS000G012082F02AtanIndex_exact q11EdgeS000G012082F02AtanRatio_exact q11EdgeS000G012082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02AtanSeries.lo = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd00acb68c6fd5ef
  have hBridge5 : q11EdgeS000G012082F02AtanSeries.hi = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea798aa909867284
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082F02AtanSeries.lo) = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082F02AtanSeries.hi) = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082F02AtanShifted.lo = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ac3d6dd744c0eaf
  have hBridge17 : q11EdgeS000G012082F02AtanShifted.hi = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_27b0b12ff9533286
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082F02AtanSeries.lo) = q11EdgeS000G012082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082F02AtanSeries.hi) = q11EdgeS000G012082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9c2174fe9141a536 : q11EdgeS000G012082F02AtanPositive.lo = N3.frac (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8892506a0afcc5af : q11EdgeS000G012082F02AtanPositive.hi = N3.frac (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F02AtanPositive_exact : atanP q11EdgeS000G012082F02AtanMagnitude = q11EdgeS000G012082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082F02AtanMagnitude q11EdgeS000G012082F02AtanReduced q11EdgeS000G012082F02AtanShifted q11EdgeS000G012082F02AtanPositive
    q11EdgeS000G012082F02AtanReduced_exact q11EdgeS000G012082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02AtanMagnitude = N3.frac (6133270002279022003181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (6133270002279022003181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6105825285454022003180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082F02AtanShifted.lo = N3.frac (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ac3d6dd744c0eaf
  have hBridge24 : q11EdgeS000G012082F02AtanShifted.hi = N3.frac (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_27b0b12ff9533286
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (17068911404067480473190400314899139062776768421476240817684414926998859958676305603790525199250219606138054749632049244925873261502228393958827 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F02AtanShifted.hi) = N3.frac (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (17068911400598177518421730721682411279730228980241736632540890831063293740714875735275170592303244805855820010308483953815377407271658665206357 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F02AtanShifted.lo) = N3.frac (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082F02AtanPositive.lo = N3.frac (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c2174fe9141a536
  have hBridge46 : q11EdgeS000G012082F02AtanPositive.hi = N3.frac (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8892506a0afcc5af
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F02AtanShifted.hi) = q11EdgeS000G012082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F02AtanShifted.lo) = q11EdgeS000G012082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082F02AtanValue_exact : atanI q11EdgeS000G012082F02AtanArgument = q11EdgeS000G012082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082F02AtanArgument q11EdgeS000G012082F02AtanMagnitude q11EdgeS000G012082F02AtanPositive q11EdgeS000G012082F02AtanValue
    q11EdgeS000G012082F02AtanMagnitude_exact q11EdgeS000G012082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02AtanArgument = N3.frac (6133270002279022003181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (6133270002279022003181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133270002279022003181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F02AtanPositive.lo = N3.frac (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c2174fe9141a536
  have hBridge10 : q11EdgeS000G012082F02AtanPositive.hi = N3.frac (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8892506a0afcc5af
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1722188843223 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41206521444090709142019966998648169157636237562220729058932083420256798737283091932376779988393012751054240254068658022489717192293751313416424389566621810688 rfl
  have hInt13 : (113960167741110913430626600053314878772473015217695889151993510582905571562683252576972997163546333709851321333082664144873680396159336983224391394962564322113 : Int) * 1099511627776 < ((1722188843223 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31550034857899540601967346170941084731163262642579808775245085517725194002868040192574944188054720161578088158718586388657096430730575752183575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G012082F02AtanPositive.lo) = N3.frac (1722188843223) 1099511627776 := root129_rdn_cert (1722188843223 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1722188843225 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41206521844074107400456577488236367950413778989197692496526983750859354636178719405604606150334751692159947095877304658979969025544382130052273809290969481215 rfl
  have hInt17 : (113960167741177085133466286719583144683802939794736815313884856184514282774993356368068610759734328727476092060656712755327468866497629469942915189335010176191 : Int) * 1099511627776 ≤ (1722188843225 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31550034457916142343530735681352885938385721215602845337650185187122638103972412719347118026112981220472381316909939752166844597479944935547726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G012082F02AtanPositive.hi) = N3.frac (1722188843225) 1099511627776 := root129_rup_cert (1722188843225 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082F02AtanValue.lo = N3.frac (1722188843223) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G012082F02AtanValue.hi = N3.frac (1722188843225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722188843223 : Int) * 1099511627776 = (1722188843223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082F02AtanPositive.lo) = q11EdgeS000G012082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722188843225 : Int) * 1099511627776 = (1722188843225 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082F02AtanPositive.hi) = q11EdgeS000G012082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082F02 : EV := ⟨⟨((3223207113653 : Rat) / 1099511627776), ((100725222305 : Rat) / 34359738368)⟩, ⟨((218597011613 : Rat) / 137438953472), ((3497552185851 : Rat) / 2199023255552)⟩, ⟨((1722188843223 : Rat) / 1099511627776), ((1722188843225 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G012082F02AtU_exact : edge q11EdgeS000G012082F02U q11EdgeS000G012082Y = q11EdgeS000G012082F02 := by
  refine q11Edge082_exact q11EdgeS000G012082F02U q11EdgeS000G012082Y q11EdgeS000G012082F02LogArgument q11EdgeS000G012082F02AtanArgument q11EdgeS000G012082F02LogValue q11EdgeS000G012082F02AtanValue q11EdgeS000G012082F02
    q11EdgeS000G012082F02LogArgument_exact q11EdgeS000G012082F02AtanArgument_exact q11EdgeS000G012082F02LogValue_exact q11EdgeS000G012082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F02U = N3.frac (6133270002279022003181) (1250114904365912845000) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (1250114904365912845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250114904365912844999 rfl
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (6133270002279022003181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133270002279022003181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082F02LogValue.lo = N3.frac (218597011613) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G012082F02LogValue.hi = N3.frac (3497552185851) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218597011613 : Int) * (137438953472 : Int) = (218597011613 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) = N3.frac (218597011613) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497552185851 : Int) * (2199023255552 : Int) = (3497552185851 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) = N3.frac (3497552185851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082F02AtanValue.lo = N3.frac (1722188843223) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G012082F02AtanValue.hi = N3.frac (1722188843225) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218597011613 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81158058141 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) - (1 : Rat)) = N3.frac (81158058141) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5924637385372428454026280960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133270002279022003181 : Int) * (81158058141 : Int) * (5924637385372428454026280960000 : Int) = (17164285635841795525475237411949 : Int) * 1250114904365912845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) - (1 : Rat))) = N3.frac (17164285635841795525475237411949) (5924637385372428454026280960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (1722188843223 : Int) * (4295362104395010629169053696 : Int) = (147703078504467360396796875 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.lo) = N3.frac (147703078504467360396796875) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5924637385372428454026280960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171814484175800425166762147840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17164285635841795525475237411949 : Int) * 4295362104395010629169053696 + (147703078504467360396796875 : Int) * 5924637385372428454026280960000) * (171814484175800425166762147840000 : Int) = (503672406579590764654653759946521 : Int) * 5924637385372428454026280960000 * 4295362104395010629169053696 := rfl
  have hBridge57 : ((q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.lo)) = N3.frac (503672406579590764654653759946521) (171814484175800425166762147840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497552185851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298528930299 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298528930299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133270002279022003181 : Int) * (1298528930299 : Int) * (2749031746812806802668194365440000 : Int) = (7964228535294323733918508105281119 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) - (1 : Rat))) = N3.frac (7964228535294323733918508105281119) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (1722188843225 : Int) * (4295362104395010629169053696 : Int) = (147703078504638889876953125 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.hi) = N3.frac (147703078504638889876953125) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7964228535294323733918508105281119 : Int) * 4295362104395010629169053696 + (147703078504638889876953125 : Int) * 2749031746812806802668194365440000) * (2749031746812806802668194365440000 : Int) = (8058758505537292623439758105281119 : Int) * 2749031746812806802668194365440000 * 4295362104395010629169053696 := rfl
  have hBridge77 : ((q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.hi)) = N3.frac (8058758505537292623439758105281119) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171814484175800425166762147840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3223207113653 : Int) * 171814484175800425166762147840000 ≤ (503672406579590764654653759946521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120403112645238361536786958647296 rfl
  have hInt80 : (503672406579590764654653759946521 : Int) * 1099511627776 < ((3223207113653 : Int)+1) * 171814484175800425166762147840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51411371530562063629975189192703 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.lo))) = N3.frac (3223207113653) 1099511627776 := root129_rdn_cert (3223207113653 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749031746812806802668194365440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3223207113760 : Int)-1) * 2749031746812806802668194365440000 < (8058758505537292623439758105281119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624660184454025835443835679801343 rfl
  have hInt84 : (8058758505537292623439758105281119 : Int) * 1099511627776 ≤ (3223207113760 : Int) * 2749031746812806802668194365440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2124371562358780967224358685638656 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.hi))) = N3.frac (3223207113760) 1099511627776 := root129_rup_cert (3223207113760 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082F02.g.lo = N3.frac (3223207113653) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3223207113653 : Int) * 1099511627776 = (3223207113653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.lo))) = q11EdgeS000G012082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082F02.g.hi = N3.frac (100725222305) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3223207113760 : Int) * 34359738368 = (100725222305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F02AtanValue.hi))) = q11EdgeS000G012082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082F02.l.lo = N3.frac (218597011613) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218597011613 : Int) * 137438953472 = (218597011613 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.lo) = q11EdgeS000G012082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082F02.l.hi = N3.frac (3497552185851) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497552185851 : Int) * 2199023255552 = (3497552185851 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F02LogValue.hi) = q11EdgeS000G012082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082F02.a.lo = N3.frac (1722188843223) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722188843223 : Int) * 1099511627776 = (1722188843223 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G012082F02AtanValue.lo = q11EdgeS000G012082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082F02.a.hi = N3.frac (1722188843225) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722188843225 : Int) * 1099511627776 = (1722188843225 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G012082F02AtanValue.hi = q11EdgeS000G012082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082F02_exact : edge (q11EdgeS000G012082X + frequencyEdge 2) q11EdgeS000G012082Y = q11EdgeS000G012082F02 := by
  rw [q11EdgeS000G012082F02U_exact]
  exact q11EdgeS000G012082F02AtU_exact

end Li2Lean.P0.Q11Data
end
